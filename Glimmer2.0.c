/*
 * Glimmer 2.0 - a UCI chess engine written in C17
 * Copyright (c) 2026 BH12963
 *
 * Permission is hereby granted, free of charge, to any person obtaining a copy
 * of this software and associated documentation files (the "Software"), to deal
 * in the Software without restriction, including without limitation the rights
 * to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
 * copies of the Software, and to permit persons to whom the Software is
 * furnished to do so, subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be included in all
 * copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
 * AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
 * OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
 * SOFTWARE.
 */
#define _POSIX_C_SOURCE 200809L /* NOLINT */

#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/select.h>
#include <time.h>
#include <unistd.h>

typedef unsigned long long U;
typedef unsigned char u8;
typedef uint16_t Move;

#define BIT(s) (1ULL << (s))
#define LSB(x) __builtin_ctzll(x)
#define POP(x) __builtin_popcountll(x)
#define FROM(m) ((m) & 63)
#define TO(m) (((m) >> 6) & 63)
#define PROMO(m) (((m) >> 12) & 7)
#define MK(f, t, p) ((Move)((f) | ((t) << 6) | ((p) << 12)))

enum {
  INF = 30000,
  MATE = 29000,
  NOEV = 29001, /* "no static eval stored" */
  MAXP = 100,
  HMAX = 2048,
  MAXT = 32,
  ECN = 1 << 20,
  PHN = 1 << 15
};

/* search parameters */
enum {
  RAZ_B = 150, RAZ_D = 100, RFP_M = 75, FUT_B = 100, FUT_M = 80,
  FUT_DEPTH = 6, LMP_N = 3, LMP_DEPTH = 8, SEEQ = 20, SEEC = 90,
  QDELTA = 200, NMP_AD = 200, ASP_W = 20, PC_M = 100, PC_S = 200
};

enum { P, N, B, R, Q, K, E };
enum { WHITE, BLACK };

typedef struct {
  U pt[6], oc[2], key;
  u8 sq[64];
  int stm, ep, cs, hm;
} Bd;

/* Shared hash slot. key holds (tag ^ data), so a torn pair never matches. */
typedef struct {
  _Atomic U key, data;
} Slot;

/* Decoded private copy of a slot. */
typedef struct {
  U k;
  short s;
  Move m;
  short ev;
  signed char d;
  u8 f; /* flag(2) | pv(1) | age(5) */
} TE;

typedef struct {
  int se;
  Move excl;
  int pc;
  int from, to;
} SS;

typedef struct {
  U k;
  short mg, eg;
} PH;

/* Move-ordering tables, one set per search thread. */
typedef struct {
  int hist[2][64][64];
  int chist[12][64][12][64];
  int chist2[12][64][12][64];
  int caphist[2][6][64][6];
  Move cmov[2][64][64];
} Hist;

#include "params.h"

/* ---------- globals ---------- */
static U Z[2][6][64], ZE[64], ZC[16], ZS;
static U NA[64], KA[64], PA[2][64], LM[3][64], FM[8], ADJ[8];
static U PM[2][64], KS1[2][64], KS2[2][64];
static u8 RT[8][64], CM[64];
static int LR[64][64];

static const char START[] =
    "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1";

static Bd G;
static int hn;
static U gh[HMAX];

static Slot *tt;
static U TM;
static int age;
static _Atomic U EC[ECN];
static Hist *hs[MAXT];

static int R0;
static long rmnodes[4096];
static long nlim;
static _Atomic int ab;
static int quitf;
static int fixedt;
static double t0, soft, hard;
static int nthreads = 1, overhead = 15, seldepth;
static _Atomic long tnodes[MAXT];

static _Thread_local Hist *H;
static _Thread_local PH pht[PHN];
static _Thread_local U hk[HMAX + MAXP + 8];
static _Thread_local SS st[MAXP + 8];
static _Thread_local int kl[MAXP + 4][2];
static _Thread_local long nodes;
static _Thread_local int rb, tid;

static void say(const char *s) {
  puts(s);
  fflush(stdout);
}

static void die(const char *msg) {
  say(msg);
  _exit(1);
}

#pragma GCC optimize("O2,no-tree-vectorize,align-functions=1,align-jumps=1,align-loops=1,align-labels=1")
/* ---------- attacks ---------- */
static U sl(U occ, int s, int k) {
  U m = LM[k][s], f = occ & m, r = __builtin_bswap64(f);
  f -= BIT(s);
  r -= __builtin_bswap64(BIT(s));
  f ^= __builtin_bswap64(r);
  return f & m;
}
static U rook(int s, U o) {
  return sl(o, s, 0) | ((U)RT[s & 7][(o >> ((s & 56) + 1)) & 63] << (s & 56));
}
static U bish(int s, U o) { return sl(o, s, 1) | sl(o, s, 2); }

static U atk_to(const Bd *b, int s, U o) {
  return (NA[s] & b->pt[N]) | (KA[s] & b->pt[K]) |
         (PA[BLACK][s] & b->pt[P] & b->oc[WHITE]) |
         (PA[WHITE][s] & b->pt[P] & b->oc[BLACK]) |
         (bish(s, o) & (b->pt[B] | b->pt[Q])) |
         (rook(s, o) & (b->pt[R] | b->pt[Q]));
}

static int att(const Bd *b, int s, int by) {
  U o = b->oc[0] | b->oc[1], m = b->oc[by];
  return (NA[s] & b->pt[N] & m) || (KA[s] & b->pt[K] & m) ||
         (PA[by ^ 1][s] & b->pt[P] & m) ||
         (bish(s, o) & (b->pt[B] | b->pt[Q]) & m) ||
         (rook(s, o) & (b->pt[R] | b->pt[Q]) & m);
}

static int in_check(const Bd *b) {
  return att(b, LSB(b->pt[K] & b->oc[b->stm]), b->stm ^ 1);
}

static int cheb(int a, int b) {
  int df = (a & 7) - (b & 7), dr = (a >> 3) - (b >> 3);
  if (df < 0)
    df = -df;
  if (dr < 0)
    dr = -dr;
  return df > dr ? df : dr;
}

#pragma GCC optimize("Os")
/* ---------- init ---------- */
static double lg(double x) { /* natural log: exponent split + atanh series */
  int e = 0;
  while (x >= 1.5) {
    x *= 0.5;
    e++;
  }
  while (x < 0.75) {
    x *= 2;
    e--;
  }
  double y = (x - 1) / (x + 1), y2 = y * y, t = y, r = 0;
  for (int k = 1; k < 30; k += 2, t *= y2)
    r += t / k;
  return 2 * r + e * 0.6931471805599453;
}

static U rnd(void) {
  static U s = 0x9E3779B97F4A7C15ULL;
  s ^= s << 13;
  s ^= s >> 7;
  s ^= s << 17;
  return s;
}

static void init(void) {
  for (int c = 0; c < 2; c++)
    for (int p = 0; p < 6; p++)
      for (int i = 0; i < 64; i++)
        Z[c][p][i] = rnd();
  for (int i = 1; i < 64; i++)
    ZE[i] = rnd();
  for (int i = 1; i < 16; i++)
    ZC[i] = rnd();
  ZS = rnd();

  static const int nd[8][2] = {{1, 2},  {2, 1},  {-1, 2},  {-2, 1},
                               {1, -2}, {2, -1}, {-1, -2}, {-2, -1}};
  for (int i = 0; i < 64; i++) {
    int f = i & 7, r = i >> 3;
    for (int k = 0; k < 8; k++) {
      int rr = r + nd[k][0], ff = f + nd[k][1];
      if (rr >= 0 && rr < 8 && ff >= 0 && ff < 8)
        NA[i] |= BIT(rr * 8 + ff);
    }
    for (int j = -1; j <= 1; j++)
      for (int k = -1; k <= 1; k++) {
        int rr = r + j, ff = f + k;
        if ((j || k) && rr >= 0 && rr < 8 && ff >= 0 && ff < 8)
          KA[i] |= BIT(rr * 8 + ff);
      }
    for (int k = -1; k <= 1; k += 2) {
      if (f + k >= 0 && f + k < 8) {
        if (r < 7)
          PA[WHITE][i] |= BIT((r + 1) * 8 + f + k);
        if (r > 0)
          PA[BLACK][i] |= BIT((r - 1) * 8 + f + k);
      }
    }
    for (int j = 0; j < 64; j++) {
      int rr = j >> 3, ff = j & 7;
      if (j == i)
        continue;
      if (ff == f)
        LM[0][i] |= BIT(j);
      if (rr - ff == r - f)
        LM[1][i] |= BIT(j);
      if (rr + ff == r + f)
        LM[2][i] |= BIT(j);
    }
    for (int c = 0; c < 2; c++)
      for (int j = 0; j < 64; j++) {
        int rr = j >> 3, d = (j & 7) - f;
        if ((c == WHITE ? rr > r : rr < r) && d >= -1 && d <= 1) {
          PM[c][i] |= BIT(j);
          if (c == WHITE ? rr == r + 1 : rr == r - 1)
            KS1[c][i] |= BIT(j);
          if (c == WHITE ? rr == r + 2 : rr == r - 2)
            KS2[c][i] |= BIT(j);
        }
      }
  }
  for (int f = 0; f < 8; f++) {
    FM[f] = 0x0101010101010101ULL << f;
    ADJ[f] = (f > 0 ? FM[f - 1] : 0) | (f < 7 ? FM[f + 1] : 0);
  }
  for (int f = 0; f < 8; f++)
    for (int i = 0; i < 64; i++) {
      int o = i << 1, a = 0;
      for (int k = f + 1; k < 8; k++) {
        a |= 1 << k;
        if (o & (1 << k))
          break;
      }
      for (int k = f - 1; k >= 0; k--) {
        a |= 1 << k;
        if (o & (1 << k))
          break;
      }
      RT[f][i] = (u8)a;
    }
  memset(CM, 15, sizeof CM);
  CM[0] = 13;
  CM[7] = 14;
  CM[4] = 12;
  CM[56] = 7;
  CM[63] = 11;
  CM[60] = 3;

  for (int i = 1; i < 64; i++)
    for (int j = 1; j < 64; j++)
      LR[i][j] = (int)(0.75 + lg(i) * lg(j) / 2.25);
}

#pragma GCC optimize("O2,no-tree-vectorize,align-functions=1,align-jumps=1,align-loops=1,align-labels=1")
/* ---------- board ---------- */
static inline void put(Bd *b, int c, int p, int s) {
  b->pt[p] |= BIT(s);
  b->oc[c] |= BIT(s);
  b->sq[s] = (u8)p;
  b->key ^= Z[c][p][s];
}

static inline void del(Bd *b, int c, int p, int s) {
  b->pt[p] &= ~BIT(s);
  b->oc[c] &= ~BIT(s);
  b->sq[s] = E;
  b->key ^= Z[c][p][s];
}

/* Plays a pseudo-legal move; returns 0 if it leaves the king in check. */
static int make(Bd *b, Move m) {
  int from = FROM(m), to = TO(m), pr = PROMO(m);
  int us = b->stm, them = us ^ 1, pt = b->sq[from], cp = b->sq[to], oe = b->ep;

  b->key ^= ZE[oe] ^ ZC[b->cs];
  b->ep = 0;
  b->hm++;

  if (cp < E) {
    del(b, them, cp, to);
    b->hm = 0;
  }
  del(b, us, pt, from);

  if (pt == P) {
    b->hm = 0;
    if (to == oe && oe && (from & 7) != (to & 7))
      del(b, them, P, to ^ 8);
    else if (to - from == 16 || from - to == 16)
      b->ep = (from + to) >> 1;
    put(b, us, pr ? pr : P, to);
  } else
    put(b, us, pt, to);

  if (pt == K && (to - from == 2 || from - to == 2)) {
    int rf = to > from ? to + 1 : to - 2;
    int rt = to > from ? to - 1 : to + 1;
    del(b, us, R, rf);
    put(b, us, R, rt);
  }
  b->cs &= CM[from] & CM[to];
  b->key ^= ZE[b->ep] ^ ZC[b->cs] ^ ZS;
  b->stm = them;
  return !att(b, LSB(b->pt[K] & b->oc[us]), them);
}

#pragma GCC optimize("Os")
/* ---------- FEN ---------- */
static int has(const Bd *b, int c, int p, int s) {
  return (int)(((b->pt[p] & b->oc[c]) >> s) & 1);
}

static int cnt(const Bd *b, int c, int p) { return POP(b->pt[p] & b->oc[c]); }

/* One king each, reachable material, no pawns on the back ranks, and the
 * side that just moved is not in check. */
static int valid(const Bd *b) {
  if (b->pt[P] & 0xFF000000000000FFULL)
    return 0;
  for (int c = 0; c < 2; c++) {
    int n = cnt(b, c, N), bs = cnt(b, c, B), r = cnt(b, c, R),
        q = cnt(b, c, Q);
    int extra = (n > 2 ? n - 2 : 0) + (bs > 2 ? bs - 2 : 0) +
                (r > 2 ? r - 2 : 0) + (q > 1 ? q - 1 : 0);
    if (cnt(b, c, K) != 1 || cnt(b, c, P) + extra > 8)
      return 0;
  }
  return !att(b, LSB(b->pt[K] & b->oc[b->stm ^ 1]), b->stm);
}

/* Writes *out and returns 1 only if the FEN describes a usable position. */
static int setfen(Bd *out, const char *s) {
  static const char PCH[] = "pnbrqk";
  Bd t;
  Bd *b = &t;
  memset(b, 0, sizeof *b);
  memset(b->sq, E, sizeof b->sq);
  int r = 7, f = 0;
  for (; *s && *s != ' '; s++) {
    if (*s == '/') {
      r--;
      f = 0;
    } else if (*s >= '1' && *s <= '8') {
      f += *s - '0';
      if (f > 8)
        return 0;
    } else {
      const char *q = strchr(PCH, *s | 32);
      if (!q || !*q || r < 0 || f > 7)
        return 0;
      put(b, *s < 'a' ? WHITE : BLACK, (int)(q - PCH), r * 8 + f);
      f++;
    }
  }
  while (*s == ' ')
    s++;
  b->stm = (*s == 'b');
  while (*s && *s != ' ')
    s++;
  while (*s == ' ')
    s++;
  for (; *s && *s != ' '; s++)
    b->cs |= *s == 'K' ? 1 : *s == 'Q' ? 2 : *s == 'k' ? 4 : *s == 'q' ? 8 : 0;
  if (!has(b, WHITE, K, 4))
    b->cs &= ~3;
  if (!has(b, WHITE, R, 7))
    b->cs &= ~1;
  if (!has(b, WHITE, R, 0))
    b->cs &= ~2;
  if (!has(b, BLACK, K, 60))
    b->cs &= ~12;
  if (!has(b, BLACK, R, 63))
    b->cs &= ~4;
  if (!has(b, BLACK, R, 56))
    b->cs &= ~8;
  while (*s == ' ')
    s++;
  if (*s >= 'a' && *s <= 'h' && s[1] == (b->stm ? '3' : '6')) {
    int ep = (s[1] - '1') * 8 + (s[0] - 'a');
    if (b->sq[ep] == E && has(b, b->stm ^ 1, P, b->stm ? ep + 8 : ep - 8))
      b->ep = ep;
  }
  while (*s && *s != ' ')
    s++;
  while (*s == ' ')
    s++;
  for (; *s >= '0' && *s <= '9' && b->hm < 1000; s++)
    b->hm = b->hm * 10 + (*s - '0');
  b->key ^= ZC[b->cs] ^ ZE[b->ep] ^ (b->stm ? ZS : 0);
  if (!valid(b))
    return 0;
  *out = t;
  return 1;
}

#pragma GCC optimize("O2,no-tree-vectorize,align-functions=1,align-jumps=1,align-loops=1,align-labels=1")
/* ---------- move gen ---------- */
static int gen(const Bd *b, Move *list, int noisy) {
  int n = 0, us = b->stm, them = us ^ 1;
  U occ = b->oc[0] | b->oc[1], mi = b->oc[us], op = b->oc[them];
  U tg = noisy ? op : ~mi;
  U x = b->pt[P] & mi;

  while (x) {
    int from = LSB(x);
    x &= x - 1;
    int r = from >> 3, up = us ? -8 : 8;
    int p7 = us ? (r == 1) : (r == 6);
    int home = us ? (r == 6) : (r == 1);
    int to = from + up;

    if (!(occ & BIT(to))) {
      if (p7) {
        list[n++] = MK(from, to, Q);
        if (!noisy) {
          list[n++] = MK(from, to, N);
          list[n++] = MK(from, to, B);
          list[n++] = MK(from, to, R);
        }
      } else if (!noisy) {
        list[n++] = MK(from, to, 0);
        if (home && !(occ & BIT(to + up)))
          list[n++] = MK(from, to + up, 0);
      }
    }
    U y = PA[us][from] & (op | (b->ep ? BIT(b->ep) : 0));
    while (y) {
      to = LSB(y);
      y &= y - 1;
      if (p7) {
        list[n++] = MK(from, to, Q);
        if (!noisy) {
          list[n++] = MK(from, to, N);
          list[n++] = MK(from, to, B);
          list[n++] = MK(from, to, R);
        }
      } else
        list[n++] = MK(from, to, 0);
    }
  }

  for (int pt = N; pt <= Q; pt++) {
    x = b->pt[pt] & mi;
    while (x) {
      int from = LSB(x);
      x &= x - 1;
      U a = pt == N   ? NA[from]
            : pt == B ? bish(from, occ)
            : pt == R ? rook(from, occ)
                      : bish(from, occ) | rook(from, occ);
      a &= tg;
      while (a) {
        int to = LSB(a);
        a &= a - 1;
        list[n++] = MK(from, to, 0);
      }
    }
  }

  int ksq = LSB(b->pt[K] & mi);
  U y = KA[ksq] & tg;
  while (y) {
    int to = LSB(y);
    y &= y - 1;
    list[n++] = MK(ksq, to, 0);
  }

  if (!noisy) {
    int c = b->cs >> (us * 2), h = us * 56;
    if ((c & 1) && !(occ & (0x60ULL << h)) && !att(b, 4 + h, them) &&
        !att(b, 5 + h, them))
      list[n++] = MK(4 + h, 6 + h, 0);
    if ((c & 2) && !(occ & (0x0EULL << h)) && !att(b, 4 + h, them) &&
        !att(b, 3 + h, them))
      list[n++] = MK(4 + h, 2 + h, 0);
  }
  return n;
}

/* ---------- SEE ---------- */
static const int V[7] = {100, 320, 330, 500, 900, 20000, 0};

static int see(const Bd *b, Move m) {
  int from = FROM(m), to = TO(m), d = 0, g[34];
  int pt = b->sq[from], us = b->stm;
  U occ = b->oc[0] | b->oc[1], fb = BIT(from);

  g[0] = V[b->sq[to]];
  if (pt == P && b->ep && to == b->ep && b->sq[to] == E)
    g[0] = 100;

  for (;;) {
    d++;
    g[d] = V[pt] - g[d - 1];
    if (-g[d - 1] < 0 && g[d] < 0)
      break;
    occ ^= fb;
    U at = atk_to(b, to, occ) & occ;
    us ^= 1;
    U s = at & b->oc[us];
    if (!s)
      break;
    pt = 0;
    while (!(s & b->pt[pt]))
      pt++;
    fb = s & b->pt[pt];
    fb &= -fb;
  }
  while (--d)
    g[d - 1] = -(-g[d - 1] > g[d] ? -g[d - 1] : g[d]);
  return g[0];
}

#pragma GCC optimize("Os")
/* ---------- eval ---------- */
#define F(i, c)                                                                \
  do {                                                                         \
    int n_ = (c);                                                              \
    mg += WI[0][(i)] * n_;                                                     \
    eg += WI[1][(i)] * n_;                                                     \
  } while (0)

static int eval_raw(const Bd *b) {
  static const int PW[6] = {0, 1, 1, 2, 4, 0}, KWT[6] = {0, 2, 2, 3, 5, 0};
  static const int MO[4] = {MOBN, MOBB, MOBR, MOBQ};
  int mg = 0, eg = 0, ph = 0;
  int ka[2] = {0}, kn[2] = {0};
  U occ = b->oc[0] | b->oc[1];
  U pwn[2] = {b->pt[P] & b->oc[WHITE], b->pt[P] & b->oc[BLACK]};
  U at[2][5] = {{0}};
  U pa[2] = {((pwn[WHITE] << 7) & ~0x8080808080808080ULL) |
                 ((pwn[WHITE] << 9) & ~0x0101010101010101ULL),
             ((pwn[BLACK] >> 9) & ~0x8080808080808080ULL) |
                 ((pwn[BLACK] >> 7) & ~0x0101010101010101ULL)};
  U all[2];
  int pmg = 0, peg = 0;

  {
    U pk = pwn[0] * 0x9E3779B97F4A7C15ULL + pwn[1] * 0xC2B2AE3D27D4EB4FULL;
    pk ^= pk >> 29;
    pk *= 0xBF58476D1CE4E5B9ULL;
    pk ^= pk >> 32;
    PH *pe = &pht[pk & (PHN - 1)];
    if (pe->k == pk) {
      pmg = pe->mg;
      peg = pe->eg;
    } else {
      for (int c = 0; c < 2; c++) {
        int sg = c ? -1 : 1;
        U x = pwn[c], pw = pwn[c], epw = pwn[c ^ 1];
        while (x) {
          int s = LSB(x);
          x &= x - 1;
          int r = c ? s ^ 56 : s;
          int f = s & 7, rr = c ? 7 - (s >> 3) : s >> 3;
          pmg += WI[0][r] * sg;
          peg += WI[1][r] * sg;
          if (!(PM[c][s] & epw)) {
            pmg += WI[0][PASS + rr - 1] * sg;
            peg += WI[1][PASS + rr - 1] * sg;
          }
          if (!(ADJ[f] & pw)) {
            pmg += WI[0][ISO] * sg;
            peg += WI[1][ISO] * sg;
          }
          if (PM[c][s] & FM[f] & pw) {
            pmg += WI[0][DBL] * sg;
            peg += WI[1][DBL] * sg;
          }
          if (BIT(s) & pa[c]) {
            pmg += WI[0][SUP] * sg;
            peg += WI[1][SUP] * sg;
          }
          if ((((BIT(s) << 1) & ~0x0101010101010101ULL) |
               ((BIT(s) >> 1) & ~0x8080808080808080ULL)) &
              pw) {
            pmg += WI[0][PHAL] * sg;
            peg += WI[1][PHAL] * sg;
          }
        }
      }
      pe->k = pk;
      pe->mg = (short)pmg;
      pe->eg = (short)peg;
    }
  }

  for (int c = 0; c < 2; c++) {
    int sg = c ? -1 : 1;
    U mine = b->oc[c], pw = pwn[c], epw = pwn[c ^ 1];
    int ek = LSB(b->pt[K] & b->oc[c ^ 1]);
    int mk = LSB(b->pt[K] & mine);
    int kf = mk & 7;
    U kz = KA[ek] | BIT(ek);
    U ma = ~(pw | pa[c ^ 1] | (b->pt[K] & mine));

    {
      U x = pw;
      while (x) {
        int s = LSB(x);
        x &= x - 1;
        if (!(PM[c][s] & epw)) {
          int rr = c ? 7 - (s >> 3) : s >> 3;
          int ahead = c ? s - 8 : s + 8;
          if (!(occ & BIT(ahead)))
            F(PFREE + rr - 1, sg);
          if (rr >= 3) {
            int f = s & 7, w = rr - 2;
            F(PASSKD, sg * w * (3 * cheb(ek, ahead) - 2 * cheb(mk, ahead)));
            U back = c ? (FM[f] & ~((BIT(s) << 1) - 1))
                       : (FM[f] & (BIT(s) - 1));
            if (back & b->pt[R] & mine)
              F(RBP, sg);
          }
        }
      }
    }

    for (int pt = N; pt <= K; pt++) {
      U x = b->pt[pt] & mine;
      while (x) {
        int s = LSB(x);
        x &= x - 1;
        int r = c ? s ^ 56 : s;
        int f = s & 7, rr = c ? 7 - (s >> 3) : s >> 3;
        ph += PW[pt];
        F(pt * 64 + r, sg);

        if (pt < K) {
          U a = pt == N   ? NA[s]
                : pt == B ? bish(s, occ)
                : pt == R ? rook(s, occ)
                          : bish(s, occ) | rook(s, occ);
          at[c][pt] |= a;
          F(MO[pt - 1] + POP(a & ma), sg);
          if (a & kz) {
            ka[c] += KWT[pt];
            kn[c]++;
          }
          if (pt == R) {
            U fm = FM[f];
            if (!(fm & pw))
              F(!(fm & epw) ? ROPEN : RSEMI, sg);
            if (rr == 6)
              F(R7, sg);
          } else if (pt == N && rr >= 3 && rr <= 5 && (BIT(s) & pa[c]) &&
                     !(PM[c][s] & ADJ[f] & epw))
            F(OUTP, sg);
          else if (pt == B && rr >= 3 && rr <= 5 && (BIT(s) & pa[c]) &&
                   !(PM[c][s] & ADJ[f] & epw))
            F(OUTPB, sg);
        }
      }
    }
    if (POP(b->pt[B] & mine) > 1)
      F(BPAIR, sg);
    F(SH1, sg * POP(pw & KS1[c][mk]));
    F(SH2, sg * POP(pw & KS2[c][mk]));
    for (int i = kf > 0 ? kf - 1 : 0; i <= (kf < 7 ? kf + 1 : 7); i++)
      if (!(FM[i] & pw))
        F(KOPEN, sg);
    all[c] = pa[c] | KA[mk] | at[c][N] | at[c][B] | at[c][R] | at[c][Q];

    {
      U push = (c ? (pw >> 8) : (pw << 8)) & ~occ;
      U r3 = c ? 0x0000FF0000000000ULL : 0x0000000000FF0000ULL;
      U push2 = (c ? ((push & r3) >> 8) : ((push & r3) << 8)) & ~occ;
      U ps = push | push2;
      U patt = c ? (((ps >> 9) & ~0x8080808080808080ULL) |
                    ((ps >> 7) & ~0x0101010101010101ULL))
                 : (((ps << 7) & ~0x8080808080808080ULL) |
                    ((ps << 9) & ~0x0101010101010101ULL));
      U thr = patt & (b->pt[N] | b->pt[B] | b->pt[R] | b->pt[Q]) & b->oc[c ^ 1];
      F(PTHR, sg * POP(thr));
      F(PAKZ, sg * POP(pa[c] & KA[ek]));

      U bb = b->pt[B] & mine;
      if (POP(bb) == 1) {
        int bs = LSB(bb);
        int col = ((bs & 7) + (bs >> 3)) & 1;
        U cmask = col ? 0x55AA55AA55AA55AAULL : 0xAA55AA55AA55AA55ULL;
        F(BPC, -sg * POP(pw & cmask));
      }
    }
  }

  mg += pmg;
  eg += peg;
  for (int c = 0; c < 2; c++) {
    int sg = c ? 1 : -1, e = c ^ 1;
    U my = b->oc[c], mi = at[e][N] | at[e][B];
    for (int pt = N; pt <= Q; pt++)
      F(THRP + pt - 1, sg * POP(b->pt[pt] & my & pa[e]));
    F(THRMR, sg * POP(b->pt[R] & my & mi));
    F(THRMQ, sg * POP(b->pt[Q] & my & (mi | at[e][R])));
    F(HANG, sg * POP(my & ~b->pt[P] & ~b->pt[K] & all[e] & ~all[c]));
    F(KATT + (kn[e] > 1 ? (ka[e] > 25 ? 25 : ka[e]) : 0), sg);
  }
  F(TEMPO, b->stm ? -1 : 1);
  if (ph > 24)
    ph = 24;

  if (!(b->pt[N] | b->pt[R] | b->pt[Q]) && POP(b->pt[B]) == 2 &&
      (b->pt[B] & b->oc[WHITE]) && (b->pt[B] & b->oc[BLACK])) {
    int b0 = LSB(b->pt[B] & b->oc[WHITE]), b1 = LSB(b->pt[B] & b->oc[BLACK]);
    if ((((b0 & 7) + (b0 >> 3)) & 1) != (((b1 & 7) + (b1 >> 3)) & 1))
      eg = eg * 5 / 8;
  }
  if (eg > 0 && eg < 150 && !pwn[WHITE])
    eg /= 2;
  if (eg < 0 && eg > -150 && !pwn[BLACK])
    eg /= 2;
  if (eg != 0) {
    int strong = eg > 0 ? WHITE : BLACK;
    U sm = b->oc[strong], wk = b->oc[strong ^ 1];
    if (!(b->pt[N] | b->pt[R] | b->pt[Q]) && POP(b->pt[B] & sm) == 1 &&
        !(b->pt[B] & wk) && !(wk & ~b->pt[K]) && (sm & b->pt[P]) &&
        !(b->pt[P] & wk)) {
      U pawns = b->pt[P] & sm;
      int file = -1;
      if (!(pawns & ~FM[0]))
        file = 0;
      else if (!(pawns & ~FM[7]))
        file = 7;
      if (file >= 0) {
        int corner = strong == WHITE ? (file ? 63 : 56) : (file ? 7 : 0);
        int wks = LSB(b->pt[K] & wk);
        int bs = LSB(b->pt[B] & sm);
        int bcol = ((bs & 7) + (bs >> 3)) & 1;
        int ccol = ((corner & 7) + (corner >> 3)) & 1;
        if (bcol != ccol && cheb(wks, corner) <= 1)
          return 0;
      }
    }
  }
  int sc = (mg * ph + eg * (24 - ph)) / 24;
  return b->stm ? -sc : sc;
}

#pragma GCC optimize("O2,no-tree-vectorize,align-functions=1,align-jumps=1,align-loops=1,align-labels=1")
static int eval(const Bd *b) {
  unsigned k = (unsigned)(b->key >> 32);
  U i = k & (ECN - 1), s = atomic_load_explicit(&EC[i], memory_order_relaxed);
  if ((unsigned)(s >> 32) == k)
    return (short)(s & 0xFFFF);
  int v = eval_raw(b);
  atomic_store_explicit(&EC[i], ((U)k << 32) | (U)(unsigned short)v,
                        memory_order_relaxed);
  return v;
}

/* ---------- hash table ---------- */
static TE tt_read(const Slot *s) {
  U d = atomic_load_explicit(&s->data, memory_order_relaxed);
  TE e;
  e.k = atomic_load_explicit(&s->key, memory_order_relaxed) ^ d;
  e.s = (short)d;
  e.m = (Move)(d >> 16);
  e.ev = (short)(d >> 32);
  e.d = (signed char)(d >> 48);
  e.f = (u8)(d >> 56);
  return e;
}

/* Returns the matching entry of the two-slot bucket; the caller checks .k */
static TE tt_probe(U key) {
  const Slot *o = &tt[key & TM & ~1ULL];
  TE e = tt_read(&o[0]);
  if (e.k != key >> 32) {
    TE e1 = tt_read(&o[1]);
    if (e1.k == key >> 32)
      return e1;
  }
  return e;
}

/* Pack alpha/beta/ply/pvflag to keep tt_store under 6 params */
typedef struct { int a, b, ply; u8 pv; } Bound;

static void tt_store(const Bd *b, int best, Move bm, int d, Bound bd, int ev) {
  Slot *o = &tt[b->key & TM & ~1ULL];
  U ck = b->key >> 32;
  TE e0 = tt_read(&o[0]), e1 = tt_read(&o[1]);
  int w = e0.k != ck && e1.k == ck;
  const TE *old = w ? &e1 : &e0;
  int s = best;
  if (s > MATE - MAXP)
    s += bd.ply;
  else if (s < -MATE + MAXP)
    s -= bd.ply;
  if (d > 127)
    d = 127;
  if (old->k != ck) {
    int s0 = e0.d - 8 * ((age - (e0.f >> 3)) & 31);
    int s1 = e1.d - 8 * ((age - (e1.f >> 3)) & 31);
    w = s1 < s0;
  } else {
    if (!bm)
      bm = old->m;
    if (old->d > d + 3 && (old->f >> 3) == age && (old->f & 3) != 3)
      return;
  }
  int flag = best >= bd.b ? 2 : best > bd.a ? 1 : 3;
  U f = (U)(flag | (bd.pv ? 4 : 0) | (age << 3));
  U data = (U)(uint16_t)s | ((U)(uint16_t)bm << 16) |
           ((U)(uint16_t)ev << 32) | ((U)(u8)d << 48) | (f << 56);
  atomic_store_explicit(&o[w].data, data, memory_order_relaxed);
  atomic_store_explicit(&o[w].key, ck ^ data, memory_order_relaxed);
}

#pragma GCC optimize("Os")
/* ---------- time and input ---------- */
static double ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1000.0 + t.tv_nsec / 1e6;
}

static long total_nodes(void) {
  tnodes[tid] = nodes;
  long s = 0;
  for (int i = 0; i < nthreads; i++)
    s += tnodes[i];
  return s;
}

static char ib[1 << 16];
static int ib_n, ib_p, ieof;

static int rd_line(char *out, int max, int block) {
  for (;;) {
    const char *nl = memchr(ib + ib_p, '\n', (size_t)(ib_n - ib_p));
    if (nl || (ieof && ib_n > ib_p)) {
      int len = nl ? (int)(nl - (ib + ib_p)) : ib_n - ib_p;
      int cp = len < max - 1 ? len : max - 1;
      memcpy(out, ib + ib_p, (size_t)cp);
      while (cp > 0 &&
             (out[cp - 1] == '\r' || out[cp - 1] == ' ' || out[cp - 1] == '\t'))
        cp--;
      out[cp] = 0;
      ib_p += nl ? len + 1 : len;
      return 1;
    }
    if (ieof)
      return -1;
    if (ib_p > 0) {
      memmove(ib, ib + ib_p, (size_t)(ib_n - ib_p));
      ib_n -= ib_p;
      ib_p = 0;
    }
    if (ib_n == (int)sizeof ib)
      ib_n = 0;
    if (!block) {
      fd_set f;
      FD_ZERO(&f);
      FD_SET(0, &f);
      struct timeval tv = {0, 0};
      if (select(1, &f, 0, 0, &tv) <= 0)
        return 0;
    }
    ssize_t r = read(0, ib + ib_n, sizeof ib - (size_t)ib_n);
    if (r > 0)
      ib_n += (int)r;
    else
      ieof = 1; /* no signal handlers are installed, so no EINTR */
  }
}

static void chk(void) {
  tnodes[tid] = nodes;
  if ((nlim && total_nodes() >= nlim) || ms() - t0 >= hard) {
    ab = 1;
    return;
  }
  if (tid)
    return;
  char buf[256];
  if (rd_line(buf, sizeof buf, 0) <= 0)
    return;
  if (!strncmp(buf, "stop", 4))
    ab = 1;
  else if (!strncmp(buf, "quit", 4)) {
    ab = 1;
    quitf = 1;
  } else if (!strncmp(buf, "isready", 7))
    say("readyok");
}

#pragma GCC optimize("O2,no-tree-vectorize,align-functions=1,align-jumps=1,align-loops=1,align-labels=1")
/* ---------- search ---------- */
static int cont1(int ply, int code, int to) {
  return ply >= 1 && st[ply - 1].pc >= 0
             ? H->chist[st[ply - 1].pc][st[ply - 1].to][code][to]
             : 0;
}
static int cont2(int ply, int code, int to) {
  return ply >= 2 && st[ply - 2].pc >= 0
             ? H->chist2[st[ply - 2].pc][st[ply - 2].to][code][to]
             : 0;
}

static void score(const Bd *b, const Move *list, int *sc, int n, Move ttm,
                  int ply) {
  Move counter =
      ply >= 1 && st[ply - 1].pc >= 0
          ? H->cmov[b->stm][st[ply - 1].from][st[ply - 1].to]
          : 0;
  for (int i = 0; i < n; i++) {
    Move m = list[i];
    int from = FROM(m), to = TO(m), pt = b->sq[from], v = b->sq[to],
        pr = PROMO(m);
    int cap = v < E || (pt == P && to == b->ep && b->ep);
    int s;
    if (m == ttm)
      s = 100000000;
    else if (cap) {
      int vv = v < E ? V[v] : 100;
      int vic = v < E ? v : P;
      s = (vv >= V[pt] || see(b, m) >= 0) ? 2000000 : -1000000;
      s += vv * 8 - pt + H->caphist[b->stm][pt][to][vic] / 16;
      if (pr == Q)
        s += 100000;
      else if (pr)
        s = -3000000;
    } else if (pr)
      s = pr == Q ? 1900000 : -3000000;
    else if (m == kl[ply][0])
      s = 1500000;
    else if (m == kl[ply][1])
      s = 1400000;
    else if (m == counter)
      s = 1300000;
    else {
      int code = b->stm * 6 + pt;
      s = H->hist[b->stm][from][to] + cont1(ply, code, to) +
          cont2(ply, code, to);
    }
    sc[i] = s;
  }
}

/* selection sort step: bring the best remaining move to index i */
static Move pick(Move *list, int *sc, int i, int n) {
  int j = i;
  for (int k = i + 1; k < n; k++)
    if (sc[k] > sc[j])
      j = k;
  Move m = list[j];
  list[j] = list[i];
  list[i] = m;
  int t = sc[j];
  sc[j] = sc[i];
  sc[i] = t;
  return m;
}

static int qs(const Bd *b, int a, int bt, int ply) {
  int inchk, best = -INF, sp = 0, legal = 0, oa = a, bm = 0;
  Move list[256], ttm = 0;
  int sc[256], ttev = NOEV;

  if (!(++nodes & 1023))
    chk();
  if (ab)
    return 0;
  if (ply >= MAXP)
    return eval(b);
  if (b->hm >= 100 && !in_check(b))
    return 0;
  if (!tid && ply > seldepth)
    seldepth = ply;

  TE e = tt_probe(b->key);
  if (e.k == b->key >> 32) {
    ttm = e.m;
    ttev = e.ev;
    int s = e.s, fl = e.f & 3;
    if (s > MATE - MAXP)
      s -= ply;
    else if (s < -MATE + MAXP)
      s += ply;
    if (fl == 1 || (fl == 2 && s >= bt) || (fl == 3 && s <= a))
      return s;
  }

  inchk = in_check(b);
  if (!inchk) {
    best = sp = ttev != NOEV ? ttev : eval(b);
    if (best >= bt)
      return best;
    if (best > a)
      a = best;
  }

  int n = gen(b, list, !inchk);
  score(b, list, sc, n, ttm, ply);

  for (int i = 0; i < n; i++) {
    Move m = pick(list, sc, i, n);

    if (!inchk) {
      if (sc[i] < 0)
        continue;
      int cv = b->sq[TO(m)] < E ? V[b->sq[TO(m)]] : 100;
      if (!PROMO(m) && sp + cv + QDELTA < a)
        continue;
    }

    Bd nb = *b;
    if (!make(&nb, m))
      continue;
    legal++;
    st[ply].pc = b->stm * 6 + b->sq[FROM(m)];
    st[ply].from = FROM(m);
    st[ply].to = TO(m);
    int v = -qs(&nb, -bt, -a, ply + 1);
    if (ab)
      return 0;
    if (v > best) {
      best = v;
      bm = m;
      if (v > a) {
        a = v;
        if (a >= bt)
          break;
      }
    }
  }
  if (inchk && !legal)
    return -MATE + ply;
  tt_store(b, best, bm, inchk ? -1 : 0, (Bound){oa, bt, ply, 0},
           inchk ? NOEV : sp);
  return best;
}

static int srch(const Bd *b, int d, int a, int bt, int ply, int nm, int cut) {
  int pv = bt - a > 1, inchk, v, best = -INF, bm = 0, played = 0, se = -INF,
      imp = 0;
  int n, nq = 0, ncq = 0, oa = a, sExt = 0, ttPv = pv;
  Move list[256], q[64], cq[64], ttm = 0, excl = st[ply].excl;
  int sc[256];
  int hit = 0, tts = 0, ttf = 0, ttd = -1, ttev = NOEV;

  if (ply) {
    if (b->hm >= 100 && !in_check(b))
      return 0;
    for (int i = ply + R0 - 2; i >= 0 && i >= ply + R0 - b->hm; i -= 2)
      if (hk[i] == b->key)
        return 0;
    if (!(b->pt[P] | b->pt[R] | b->pt[Q]) && POP(b->pt[N] | b->pt[B]) < 2)
      return 0;
    if (a < -MATE + ply)
      a = -MATE + ply;
    if (bt > MATE - ply - 1)
      bt = MATE - ply - 1;
    if (a >= bt)
      return a;
  }

  hk[R0 + ply] = b->key;
  inchk = in_check(b);
  if (inchk)
    d++;
  if (d <= 0)
    return qs(b, a, bt, ply);
  if (ply >= MAXP - 1)
    return eval(b);
  if (!(++nodes & 1023))
    chk();
  if (ab)
    return 0;
  if (!tid && ply > seldepth)
    seldepth = ply;

  TE e = tt_probe(b->key);
  if (e.k == b->key >> 32) {
    hit = 1;
    ttm = e.m;
    ttd = e.d;
    ttf = e.f & 3;
    tts = e.s;
    ttev = e.ev;
    if (tts > MATE - MAXP)
      tts -= ply;
    else if (tts < -MATE + MAXP)
      tts += ply;
    ttPv = pv || (e.f & 4);
    if (!pv && !excl && ttd >= d) {
      if (ttf == 1 || (ttf == 2 && tts >= bt) || (ttf == 3 && tts <= a))
        return tts;
    }
  }

  if (!inchk)
    se = ttev != NOEV ? ttev : eval(b);
  st[ply].se = se;
  imp = ply >= 2 && !inchk && st[ply - 2].se > -INF && se > st[ply - 2].se;

  if (!pv && !inchk && ply && !excl) {
    /* verified razoring */
    if (d <= 3 && se + RAZ_B + RAZ_D * d <= a) {
      v = qs(b, a, bt, ply);
      if (ab)
        return 0;
      if (v <= a)
        return v;
    }
    /* reverse futility */
    if (d <= 7 && se - RFP_M * (d - imp) >= bt && se < MATE - MAXP &&
        bt > -MATE + MAXP)
      return se;
    /* null move */
    if (nm && d >= 3 && se >= bt && (b->oc[b->stm] & ~(b->pt[P] | b->pt[K]))) {
      Bd nb = *b;
      nb.key ^= ZE[nb.ep] ^ ZS;
      nb.ep = 0;
      nb.stm ^= 1;
      nb.hm++;
      int r = 3 + d / 3 + (se - bt > 600 ? 3 : (se - bt) / NMP_AD);
      st[ply].pc = -1;
      v = -srch(&nb, d - 1 - r, -bt, -bt + 1, ply + 1, 0, !cut);
      if (ab)
        return 0;
      if (v >= bt)
        return v >= MATE - MAXP ? bt : v;
    }
    /* ProbCut */
    if (d >= 5 && bt < MATE - MAXP && bt > -MATE + MAXP &&
        !(hit && ttd >= d - 3 && tts < bt + PC_M)) {
      int pb = bt + PC_M;
      n = gen(b, list, 1);
      score(b, list, sc, n, 0, ply);
      for (int i = 0; i < n; i++) {
        Move m = pick(list, sc, i, n);
        int to = TO(m), vv = b->sq[to] < E ? V[b->sq[to]] : 100;
        if (sc[i] < 0)
          continue;
        if (PROMO(m) != Q && se + vv + PC_S < pb)
          continue;
        if (see(b, m) < 0)
          continue;
        Bd nb = *b;
        if (!make(&nb, m))
          continue;
        st[ply].pc = b->stm * 6 + b->sq[FROM(m)];
        st[ply].from = FROM(m);
        st[ply].to = to;
        v = -qs(&nb, -pb, -pb + 1, ply + 1);
        if (ab)
          return 0;
        if (v >= pb)
          v = -srch(&nb, d - 4, -pb, -pb + 1, ply + 1, 1, !cut);
        if (ab)
          return 0;
        if (v >= pb) {
          tt_store(b, v, m, d - 3, (Bound){oa, pb, ply, (u8)ttPv}, se);
          return v;
        }
      }
    }
  }

  /* singular extension */
  if (ply && !excl && d >= 8 && ttm && hit && ttd >= d - 3 && ttf != 3 &&
      tts < MATE - MAXP && tts > -MATE + MAXP) {
    int sb = tts - 2 * d, sd = (d - 1) / 2;
    st[ply].excl = ttm;
    v = srch(b, sd, sb - 1, sb, ply, nm, cut);
    st[ply].excl = 0;
    if (ab)
      return 0;
    if (v < sb) {
      sExt = 1;
      if (!pv && v < sb - 25 && d < 16)
        sExt = 2;
    } else if (sb >= bt)
      return sb; /* multicut */
    else if (tts >= bt)
      sExt = -1;
  }

  if (!ttm && d >= 4)
    d--;
  n = gen(b, list, 0);
  score(b, list, sc, n, ttm, ply);

  for (int i = 0; i < n; i++) {
    Move m = pick(list, sc, i, n);

    if (m == excl)
      continue;

    int from = FROM(m), to = TO(m), pc = b->sq[from], pr = PROMO(m);
    int cap = b->sq[to] < E || (pc == P && to == b->ep && b->ep);
    int quiet = !cap && !pr;

    Bd nb = *b;
    if (!make(&nb, m))
      continue;
    __builtin_prefetch(&tt[(nb.key & TM) & ~1ULL]);

    int gc = played ? in_check(&nb) : 0;

    if (!pv && !inchk && best > -MATE + MAXP && played > 0 && !gc) {
      if (quiet) {
        if (d <= LMP_DEPTH && played >= (LMP_N + d * d) / (2 - imp))
          continue;
        if (d <= FUT_DEPTH && se + FUT_B + FUT_M * d <= a)
          continue;
        if (d <= 7 && see(b, m) < -SEEQ * d * d)
          continue;
      } else if (cap && !pr && d <= 7 && see(b, m) < -SEEC * d)
        continue;
    }

    played++;
    if (quiet && nq < 64)
      q[nq++] = m;
    if (cap && ncq < 64)
      cq[ncq++] = m;

    int ext = m == ttm ? sExt : 0;
    int r = 0;
    if (d >= 3 && played > 1 && (quiet || (cap && sc[i] < 0))) {
      r = LR[d < 64 ? d : 63][played < 64 ? played : 63];
      if (!pv)
        r++;
      if (cut)
        r++;
      if (ttPv)
        r--;
      if (imp)
        r--;
      if (gc || inchk)
        r--;
      int code = b->stm * 6 + pc, h;
      if (quiet)
        h = H->hist[b->stm][from][to] + cont1(ply, code, to) +
            cont2(ply, code, to);
      else
        h = H->caphist[b->stm][pc][to][b->sq[to] < E ? b->sq[to] : P];
      int hr = h / 10000;
      if (hr > 2)
        hr = 2;
      if (hr < -2)
        hr = -2;
      r -= hr;
      if (ext > 0 && r > 0)
        r--;
      if (r < 0)
        r = 0;
      if (r > d - 2)
        r = d - 2;
    }

    st[ply].pc = b->stm * 6 + pc;
    st[ply].from = from;
    st[ply].to = to;

    long n0 = nodes;
    if (played == 1) {
      v = -srch(&nb, d - 1 + ext, -bt, -a, ply + 1, 1, pv ? 0 : !cut);
    } else {
      v = -srch(&nb, d - 1 - r + ext, -a - 1, -a, ply + 1, 1, !cut);
      if (v > a && r)
        v = -srch(&nb, d - 1 + ext, -a - 1, -a, ply + 1, 1, !cut);
      if (v > a && v < bt)
        v = -srch(&nb, d - 1 + ext, -bt, -a, ply + 1, 1, 0);
    }
    if (ab)
      return 0;
    if (!ply && !tid)
      rmnodes[from * 64 + to] += nodes - n0;

    if (v > best) {
      best = v;
      bm = m;
      if (v > a) {
        a = v;
        if (!ply)
          rb = m;
        if (a >= bt) {
          int bn = d * d > 400 ? 400 : d * d;
          int us = b->stm;
          if (quiet) {
            if (kl[ply][0] != m) {
              kl[ply][1] = kl[ply][0];
              kl[ply][0] = m;
            }
            if (ply >= 1 && st[ply - 1].pc >= 0)
              H->cmov[us][st[ply - 1].from][st[ply - 1].to] = m;
            for (int k = 0; k < nq; k++) {
              Move mm = q[k];
              int g = (mm == m) ? bn : -bn;
              int ag = g < 0 ? -g : g;
              int mf = FROM(mm), mt = TO(mm);
              int code = us * 6 + b->sq[mf];
              int *h = &H->hist[us][mf][mt];
              *h += g - *h * ag / 16384;
              if (ply >= 1 && st[ply - 1].pc >= 0) {
                h = &H->chist[st[ply - 1].pc][st[ply - 1].to][code][mt];
                *h += g - *h * ag / 16384;
              }
              if (ply >= 2 && st[ply - 2].pc >= 0) {
                h = &H->chist2[st[ply - 2].pc][st[ply - 2].to][code][mt];
                *h += g - *h * ag / 16384;
              }
            }
          } else if (cap) {
            for (int k = 0; k < ncq; k++) {
              Move mm = cq[k];
              int g = (mm == m) ? bn : -bn;
              int ag = g < 0 ? -g : g;
              int mf = FROM(mm), mt = TO(mm);
              int vv = b->sq[mt] < E ? b->sq[mt] : P;
              int *h = &H->caphist[us][b->sq[mf]][mt][vv];
              *h += g - *h * ag / 16384;
            }
          }
          break;
        }
      }
    }
  }

  if (!played)
    return excl ? a : (inchk ? -MATE + ply : 0);

  if (!excl)
    tt_store(b, best, bm, d, (Bound){oa, bt, ply, (u8)ttPv},
             inchk ? NOEV : se);
  return best;
}

#pragma GCC optimize("Os")
/* ---------- UCI ---------- */
static void mstr(Move m, char *s) {
  if (!m) {
    memcpy(s, "0000", 5);
    return;
  }
  int p = PROMO(m);
  s[0] = (char)('a' + (FROM(m) & 7));
  s[1] = (char)('1' + (FROM(m) >> 3));
  s[2] = (char)('a' + (TO(m) & 7));
  s[3] = (char)('1' + (TO(m) >> 3));
  s[4] = p ? "?nbrq"[p] : 0;
  s[5] = 0;
}

static int num(const char *s) {
  long v = strtol(s, NULL, 10);
  if (v > 1000000000L)
    return 1000000000;
  if (v < -1000000000L)
    return -1000000000;
  return (int)v;
}

static int arg(const char *l, const char *k, int def) {
  const char *p = strstr(l, k);
  return p ? num(p + strlen(k)) : def;
}

static int clampi(int v, int lo, int hi) {
  return v < lo ? lo : v > hi ? hi : v;
}

static void pvline(int depth, char *out) {
  Bd nb = G;
  size_t len = 0;
  out[0] = 0;
  for (int i = 0; i < depth && i < 64; i++) {
    TE e = tt_probe(nb.key);
    if (e.k != nb.key >> 32 || !e.m)
      break;
    Move l[256];
    int n = gen(&nb, l, 0), ok = 0;
    for (int j = 0; j < n; j++)
      if (l[j] == e.m) {
        Bd t = nb;
        if (make(&t, l[j])) {
          ok = 1;
          nb = t;
        }
        break;
      }
    if (!ok)
      break;
    mstr(e.m, out + len);
    len += strlen(out + len);
    out[len++] = ' ';
    out[len] = 0;
  }
}

static void report(int d, int sc) {
  char pv[512];
  pvline(d, pv);
  long tn = total_nodes();
  int el = (int)(ms() - t0);
  printf("info depth %d seldepth %d ", d, seldepth);
  if (sc > MATE - MAXP)
    printf("score mate %d ", (MATE - sc + 1) / 2);
  else if (sc < -MATE + MAXP)
    printf("score mate %d ", -((MATE + sc + 1) / 2));
  else
    printf("score cp %d ", sc);
  printf("nodes %ld nps %ld time %d pv %s\n", tn,
         el > 0 ? tn * 1000 / el : tn, el, pv);
  fflush(stdout);
}

static void init_thread_state(void) {
  for (int i = 0; i < MAXP + 8; i++) {
    st[i].se = -INF;
    st[i].pc = -1;
    st[i].excl = 0;
  }
  memset(kl, 0, sizeof kl);
  memset(H->cmov, 0, sizeof H->cmov);
  memcpy(hk, gh, (size_t)hn * sizeof gh[0]);
}

static Move think(int md) {
  Move list[256], lastgood = 0, first = 0;
  int n = gen(&G, list, 0), nl = 0, sc = 0, pbm = 0, stab = 0;

  for (int i = 0; i < n; i++) {
    Bd nb = G;
    if (make(&nb, list[i])) {
      if (!nl)
        first = list[i];
      nl++;
    }
  }
  rb = first;
  init_thread_state();

  double lim = soft;
  if (nl > 1)
    for (int d = 1; d <= md && d < MAXP - 4; d++) {
      int a = -INF, bt = INF, w = ASP_W, v;
      seldepth = 0;
      if (d >= 5) {
        a = sc - w;
        bt = sc + w;
      }
      for (;;) {
        v = srch(&G, d, a, bt, 0, 0, 0);
        if (ab)
          break;
        if (v <= a) {
          a = v - w < -INF ? -INF : v - w;
          w *= 2;
          if (w > 400)
            a = -INF;
          if (d >= 6)
            lim = soft * 1.6;
        } else if (v >= bt) {
          bt = v + w > INF ? INF : v + w;
          w *= 2;
          if (w > 400)
            bt = INF;
          if (d >= 6 && lim < soft * 1.3)
            lim = soft * 1.3;
        } else
          break;
      }
      if (ab)
        break;
      if (d >= 6 && v < sc - 30)
        lim = soft * 1.6;
      sc = v;
      lastgood = (Move)rb;
      if (rb == pbm)
        stab++;
      else {
        stab = 0;
        pbm = rb;
      }
      report(d, sc);
      double el = ms() - t0;
      double nf = 1.0;
      if (!fixedt && nodes > 0 && rb) {
        double frac = (double)rmnodes[FROM(rb) * 64 + TO(rb)] / nodes;
        if (frac > 0.7)
          nf = 1.35;
        else if (frac > 0.5)
          nf = 1.15;
        else if (frac < 0.18 && stab >= 2)
          nf = 0.8;
      }
      double sf = fixedt ? 1.0 : stab >= 4 ? 0.3 : stab >= 2 ? 0.45 : 0.6;
      if (el > lim * sf * nf)
        break;
      if (d >= 8 && (sc > MATE - MAXP || sc < -MATE + MAXP))
        break;
    }
  if (ab && lastgood && rb != lastgood)
    rb = lastgood;
  return (Move)rb;
}

static void *helper_main(void *p) {
  tid = *(const int *)p;
  H = hs[tid];
  nodes = 0;
  init_thread_state();
  for (int d = 1; d < MAXP - 4 && !ab; d++)
    srch(&G, d, -INF, INF, 0, 0, 0);
  tnodes[tid] = nodes;
  return NULL;
}

/* Blocks until "stop" or "quit" after an infinite search ends early. */
static void wait_stop(void) {
  char w[256];
  while (rd_line(w, sizeof w, 1) > 0) {
    if (!strncmp(w, "stop", 4))
      break;
    if (!strncmp(w, "quit", 4)) {
      quitf = 1;
      break;
    }
    if (!strncmp(w, "isready", 7))
      say("readyok");
  }
}

static void go(const char *ln) {
  int mt = arg(ln, "movetime ", -1);
  int md = arg(ln, "depth ", 64);
  int infinite = strstr(ln, "infinite") != NULL;
  const char *clk = G.stm ? "btime " : "wtime ";
  nlim = arg(ln, "nodes ", 0);

  soft = hard = 1e9;
  if (infinite) {
    md = MAXP - 5;
  } else if (mt > 0) {
    hard = mt - overhead;
    if (hard < 2)
      hard = 2;
    soft = hard;
  } else if (strstr(ln, clk)) {
    int rem = arg(ln, clk, 0);
    int inc = arg(ln, G.stm ? "binc " : "winc ", 0);
    int mtg = arg(ln, "movestogo ", 0);
    if (rem < 0)
      rem = 0;
    soft = (double)rem / (mtg > 0 ? mtg : 25) + inc * 0.75;
    hard = soft * 5;
    if (hard > rem * 0.35)
      hard = rem * 0.35;
    if (soft > hard)
      soft = hard;
    hard -= overhead;
    if (hard < 2)
      hard = 2;
  }
  fixedt = mt > 0 && !infinite;
  t0 = ms();
  ab = 0;
  nodes = 0;
  tid = 0;
  for (int i = 0; i < MAXT; i++)
    tnodes[i] = 0;
  memset(rmnodes, 0, sizeof rmnodes);
  age = (age + 1) & 31;
  R0 = hn - 1;

  pthread_t th[MAXT];
  int ids[MAXT];
  int nh = 0;
  while (nh + 1 < nthreads) {
    int id = nh + 1;
    if (!hs[id])
      hs[id] = calloc(1, sizeof(Hist));
    ids[nh] = id;
    if (!hs[id] || pthread_create(&th[nh], NULL, helper_main, &ids[nh]))
      break;
    nh++;
  }

  char s[8];
  mstr(think(md), s);
  int stopped = ab;
  ab = 1;
  for (int i = 0; i < nh; i++)
    pthread_join(th[i], NULL);
  if (infinite && !stopped)
    wait_stop();
  printf("bestmove %s\n", s);
  fflush(stdout);
}

/* Applies one move in UCI notation; returns 0 if it is not legal. */
static int play(const char *tok) {
  size_t len = 0;
  while (tok[len] && tok[len] != ' ')
    len++;
  Move list[256];
  int n = gen(&G, list, 0);
  for (int i = 0; i < n; i++) {
    char s[8];
    mstr(list[i], s);
    if (strlen(s) != len || strncmp(s, tok, len) != 0)
      continue;
    Bd nb = G;
    if (!make(&nb, list[i]))
      return 0;
    G = nb;
    if (hn == HMAX) {
      memmove(gh, gh + 1, (HMAX - 1) * sizeof gh[0]);
      hn--;
    }
    gh[hn++] = G.key;
    return 1;
  }
  return 0;
}

static void new_position(void) {
  hn = 0;
  gh[hn++] = G.key;
}

static void pos(const char *ln) {
  if (strstr(ln, "startpos"))
    setfen(&G, START);
  else {
    const char *f = strstr(ln, "fen ");
    if (!f || !setfen(&G, f + 4)) {
      say("info string invalid position ignored");
      return;
    }
  }
  new_position();
  const char *p = strstr(ln, "moves");
  if (!p)
    return;
  for (p += 5;;) {
    while (*p == ' ')
      p++;
    if (!play(p))
      break;
    while (*p && *p != ' ')
      p++;
  }
}

static void alloc_tt(int mb) {
  U limit = (U)clampi(mb, 1, 4096) << 20;
  U n = 1;
  while (n * 2 * sizeof(Slot) <= limit)
    n *= 2;
  free(tt);
  tt = calloc(n, sizeof(Slot));
  while (!tt && n > 1U << 16) {
    n >>= 1;
    tt = calloc(n, sizeof(Slot));
  }
  if (!tt)
    die("info string cannot allocate transposition table");
  TM = n - 1;
}

static void clear_tables(void) {
  memset(tt, 0, (TM + 1) * sizeof(Slot));
  for (int i = 0; i < MAXT; i++)
    if (hs[i])
      memset(hs[i], 0, sizeof(Hist));
}

static void setoption(const char *ln) {
  const char *p = strstr(ln, "value ");
  if (!p)
    return;
  int v = num(p + 6);
  if (strstr(ln, "Hash"))
    alloc_tt(v);
  else if (strstr(ln, "Threads"))
    nthreads = clampi(v, 1, MAXT);
  else if (strstr(ln, "Overhead"))
    overhead = clampi(v, 0, 1000);
}

int main(void) {
  static char ln[sizeof ib];
  init();
  hs[0] = calloc(1, sizeof(Hist));
  if (!hs[0])
    die("info string out of memory");
  H = hs[0];
  alloc_tt(64);
  setfen(&G, START);
  new_position();

  while (!quitf && rd_line(ln, sizeof ln, 1) > 0) {
    if (!strncmp(ln, "uci", 3) && !ln[3])
      say("id name Glimmer 2.0\nid author Bach Bui Hoang\n"
          "option name Hash type spin default 64 min 1 max 4096\n"
          "option name Threads type spin default 1 min 1 max 32\n"
          "option name Move Overhead type spin default 15 min 0 max 1000\n"
          "uciok");
    else if (!strncmp(ln, "isready", 7))
      say("readyok");
    else if (!strncmp(ln, "ucinewgame", 10))
      clear_tables();
    else if (!strncmp(ln, "position", 8))
      pos(ln);
    else if (!strncmp(ln, "go", 2))
      go(ln);
    else if (!strncmp(ln, "setoption", 9))
      setoption(ln);
    else if (!strncmp(ln, "quit", 4))
      break;
  }
  return 0;
}

#ifdef GLIMMER_TINY
/* minimal _start: skips crt1/crti/crtbegin (saves ~400 bytes of ELF) */
__asm__(".text\n.globl _start\n.type _start,@function\n_start:\n"
        "xor %ebp,%ebp\n"
        "mov %rdx,%r9\n"
        "pop %rsi\n"
        "mov %rsp,%rdx\n"
        "and $-16,%rsp\n"
        "push %rax\n"
        "push %rsp\n"
        "xor %r8d,%r8d\n"
        "xor %ecx,%ecx\n"
        "mov $main,%rdi\n"
        "call *__libc_start_main@GOTPCREL(%rip)\n"
        "hlt\n");
#endif
