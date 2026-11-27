<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Third-Party Notices

This repository vendors three unmodified MIT-licensed open-source components inside `third_party/` strictly for classical differential simulation and quantum-geometry illustration (outside the Lean 4 formal proof trust base):

1. **Moonlab (`third_party/moonlab`)** — `tsotchke/moonlab` v1.2.1 (prebuilt WASM classical state-vector simulator), Copyright (c) 2024–2026 Tsotchke, MIT License (`third_party/moonlab/LICENSE`, `third_party/moonlab/PROVENANCE.md`).
2. **QGTL (`third_party/qgtl`)** — `tsotchke/quantum_geometric_tensor` v0.777 (Fubini–Study `differential_geometry.c` kernel), Copyright (c) 2024 Tsotchke, MIT License (`third_party/qgtl/LICENSE`, `third_party/qgtl/PROVENANCE.md`).
3. **Quantum RNG Mixers (`third_party/quantum_rng`)** — `tsotchke/quantum_rng` (commit `1a77e77`, classical deterministic 64-bit integer mixers `splitmix64`, `hadamard_mix`, `absorb_seed`), Copyright (c) 2024 Tsotchke, MIT License (`third_party/quantum_rng/LICENSE`, `third_party/quantum_rng/PROVENANCE.md`).

All upstream copyright notices, MIT license texts, and provenance logs are preserved verbatim in `third_party/`.
