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

CBMC_FLAGS ?= --signed-overflow-check --bounds-check --pointer-check

cbmc:
	cbmc cbmc_qls.c $(CBMC_FLAGS) --function cbmc_zsqrt_safety
	cbmc cbmc_qls.c $(CBMC_FLAGS) --function cbmc_zbiquad_safety --unwind 17
	cbmc cbmc_qls.c $(CBMC_FLAGS) --function cbmc_mcisqls_curve_safety
	cbmc cbmc_qls.c $(CBMC_FLAGS) --function cbmc_bjorck_and_dot_safe --unwind 20

clean:
	rm -f verify_qls_c11 verify_qls_c11.exe fuzz_qls fuzz_qls.exe cbmc_qls cbmc_qls.exe
