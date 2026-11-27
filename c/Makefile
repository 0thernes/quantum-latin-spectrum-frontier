# SPDX-License-Identifier: Apache-2.0
CC ?= gcc
CFLAGS := -std=c11 -O2 -Wall -Wextra -Werror -Wconversion -Wshadow
SAN_FLAGS ?=

ifeq ($(OS),Windows_NT)
  EXE := .exe
else
  EXE :=
endif

all: verify_qls_c11$(EXE) fuzz_qls$(EXE) cbmc_qls$(EXE)

verify_qls_c11$(EXE): verify_qls_c11.c
	$(CC) $(CFLAGS) $(SAN_FLAGS) verify_qls_c11.c -o verify_qls_c11$(EXE)

fuzz_qls$(EXE): fuzz_qls.c
	$(CC) $(CFLAGS) $(SAN_FLAGS) fuzz_qls.c -o fuzz_qls$(EXE)

cbmc_qls$(EXE): cbmc_qls.c
	$(CC) $(CFLAGS) $(SAN_FLAGS) cbmc_qls.c -o cbmc_qls$(EXE)

test: all
	./verify_qls_c11$(EXE)
	./fuzz_qls$(EXE)
	./cbmc_qls$(EXE)

cbmc:
	cbmc cbmc_qls.c --signed-overflow-check --bounds-check --pointer-check --unwind 8

clean:
	rm -f verify_qls_c11 verify_qls_c11.exe fuzz_qls fuzz_qls.exe cbmc_qls cbmc_qls.exe
