# SPDX-License-Identifier: Apache-2.0
# Command runner for quantum-latin-spectrum-frontier

default:
    @just --list

lean:
    cd lean && lake build && lake build PalomarChallenge && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh PalomarSolution

rust:
    cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release

zig:
    cd zig && zig test verify_qls.zig && zig run verify_qls.zig

native:
    cd asm && make test
    cd c && make test
    cd cpp && make test

stack:
    cd stack && node qls_moonlab.cjs
    cd stack && gcc -std=gnu11 -O2 -I ../third_party/qgtl/include -I ../third_party/qgtl/stub ../third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c qls_qgtl.c -o qls_qgtl -lm && ./qls_qgtl
    cd stack && gcc -std=c11 -O2 -Wall -Wextra -Werror qls_qrng.c -o qls_qrng && ./qls_qrng

test:
    python examples/quickstart_demo.py
    python tests/test_all.py
    python scripts/check_readme_axioms.py

paper:
    python scripts/generate_figures.py
    cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
    python scripts/package_dist.py

reproduce: lean rust zig native stack test paper
    python scripts/generate_manifests.py
    python scripts/stamp_timestamps.py --verify --negative-test

rollback tag="v1.0.0":
    git checkout "{{tag}}" -- dist/ data/ MANIFEST.sha256

all: reproduce
