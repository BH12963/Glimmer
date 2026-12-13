# Glimmer 2.0 - a UCI chess engine written in C17
# Copyright (c) 2026 BH12963
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.

# Optional size-optimised Linux x86-64 build (target < 30 KB).
# Needs gcc, strip, python3, glibc >= 2.34.

CC      := gcc
TARGET  := glimmer
SRC     := glimmer.c
LD_FILE := min.ld

CFLAGS  := -std=gnu17 -Os -pthread -no-pie -fno-pie -nostartfiles -DGLIMMER_TINY \
           -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-stack-protector -fno-ident \
           -fcf-protection=none -fno-plt -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=0 \
           -ffunction-sections -fdata-sections

LDFLAGS := -Wl,--gc-sections -Wl,--build-id=none -Wl,--hash-style=gnu -Wl,-z,norelro \
           -Wl,-T,$(LD_FILE) -s

SSTRIP_PY := \
import struct, sys; \
d = bytearray(open(sys.argv[1], 'rb').read()); \
phoff, = struct.unpack_from('<Q', d, 0x20); \
phentsize, phnum = struct.unpack_from('<HH', d, 0x36); \
end = max((struct.unpack_from('<Q', d, phoff + i * phentsize + 8)[0] + struct.unpack_from('<Q', d, phoff + i * phentsize + 32)[0] for i in range(phnum) if struct.unpack_from('<I', d, phoff + i * phentsize)[0] in (1, 2, 4, 7, 0x6474e550, 0x6474e551, 6, 3)), default=0); \
struct.pack_into('<Q', d, 0x28, 0); \
struct.pack_into('<HHH', d, 0x3a, 0, 0, 0); \
open(sys.argv[1], 'wb').write(d[:end])

.PHONY: all clean

all: $(TARGET)

$(TARGET): $(SRC) $(LD_FILE)
	@rm -f $(TARGET)
	@log=$$($(CC) $(CFLAGS) $(LDFLAGS) $(SRC) -o $(TARGET) 2>&1) || { printf '%s\n' "$$log" >&2; exit 1; }; \
	printf '%s\n' "$$log" | grep -v 'RWX permissions' >&2 || true
	@strip -s -R .comment -R .note.gnu.property $(TARGET) 2>/dev/null || true
	@python3 -c "$(SSTRIP_PY)" $(TARGET)
	@chmod +x $(TARGET)
	@size=$$(wc -c < $(TARGET)); \
	echo "$(TARGET): $$size bytes"; \
	[ "$$size" -lt 30000 ] || { echo "ERROR: binary must be under 30000 bytes" >&2; exit 1; }

clean:
	@rm -f $(TARGET)

