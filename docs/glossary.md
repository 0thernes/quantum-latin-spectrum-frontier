<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Glossary of Terms

- **$\QLS(v)$ (Quantum Latin Square):** A $v \times v$ array of unit vectors in $\mathbb{C}^v$ such that every row and every column forms an orthonormal basis of $\mathbb{C}^v$.
- **Cardinality $c(Q)$:** The number of pairwise projectively distinct rays $\{[\,|Q_{i,j}\rangle\,] \in \mathbb{CP}^{v-1}\}$ appearing in a $\QLS(v)$; $c(Q) \in [v, v^2] \setminus \{v+1\}$.
- **$\POA(m)$ (Punctured Orthonormal Array):** An $m \times m$ array punctured on its main diagonal whose punctured rows and columns each form an orthonormal basis of $\mathbb{C}^{m-1}$.
- **$\ISQLS(n)$ / $\MCISQLS(n)$:** An idempotent ($|Q_{i,i}\rangle \sim |i\rangle$) and projectively symmetric ($|Q_{i,j}\rangle \sim |Q_{j,i}\rangle$) quantum Latin square of order $n$; maximal-cardinality ($\MCISQLS(n)$) attains the upper-triangular bound $\binom{n+1}{2} = n(n+1)/2$.
- **$\OQLS(n)$ / $\MCOQLS(n)$:** A pair of quantum Latin squares inducing a $2$-unitary operator (perfect tensor) on $\mathbb{C}^n \otimes \mathbb{C}^n$; maximal cardinality attains $(n^2, n^2)$.
- **Björck Circulant Hadamard $C_p$:** For prime $p \equiv 3 \pmod 4$, the circulant complex Hadamard matrix with entries $1$ on Paley quadratic residues $S_p$ and $\alpha_p = (-(p-1)+2i\sqrt{p})/(p+1)$ elsewhere.
- **Unitary Error Basis (UEB):** A basis of $d^2$ unitary $d \times d$ matrices pairwise orthogonal under the Hilbert–Schmidt inner product $\mathrm{Tr}(U_a^\dagger U_b) = d\,\delta_{ab}$, canonically induced by a $\QLS(d)$ via Musto–Vicary.
- **Fubini–Study Metric $g_{tt}$:** The canonical Riemannian metric on complex projective space $\mathbb{CP}^{n-1}$, measuring infinitesimal geodesic speed of a parameterized ray family $|v(t)\rangle$.
- **Palomar Comparator:** A multi-kernel Lean 4 verification protocol comparing an unedited challenge specification (`PalomarChallenge.lean`) against an independent solution module (`PalomarSolution.lean`) across six independent proof checkers.
