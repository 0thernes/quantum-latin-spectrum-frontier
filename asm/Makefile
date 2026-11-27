# SPDX-License-Identifier: Apache-2.0
CC ?= gcc
NASM ?= nasm
CFLAGS := -std=c11 -O2 -Wall -Wextra -Werror -Wconversion -Wshadow

ifeq ($(OS),Windows_NT)
  NASM_FMT := -f win64 -DWIN64
  EXE := .exe
else
  NASM_FMT := -f elf64
  EXE :=
endif

all: verify_asm$(EXE)

exact_gram_x64.o: exact_gram_x64.asm
	$(NASM) $(NASM_FMT) exact_gram_x64.asm -o exact_gram_x64.o

verify_asm$(EXE): exact_gram_x64.o asm_harness.c
	$(CC) $(CFLAGS) asm_harness.c exact_gram_x64.o -o verify_asm$(EXE)

test: verify_asm$(EXE)
	./verify_asm$(EXE)

clean:
	rm -f exact_gram_x64.o verify_asm verify_asm.exe
