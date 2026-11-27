# SPDX-License-Identifier: Apache-2.0
CXX ?= g++
CXXFLAGS := -std=c++20 -O2 -Wall -Wextra -Werror -Wconversion -Wshadow

ifeq ($(OS),Windows_NT)
  EXE := .exe
else
  EXE :=
endif

all: verify_qls_cpp20$(EXE)

verify_qls_cpp20$(EXE): verify_qls_cpp20.cpp
	$(CXX) $(CXXFLAGS) verify_qls_cpp20.cpp -o verify_qls_cpp20$(EXE)

test: all
	./verify_qls_cpp20$(EXE)

clean:
	rm -f verify_qls_cpp20 verify_qls_cpp20.exe
