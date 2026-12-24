# The symmetric Euclidean Hamiltonian constraint of loop quantum gravity is essentially self-adjoint

**Arhan Canli** (Quantavane). Preprint, version 1.3, 24 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

In 1996 Thomas Thiemann constructed a symmetric Euclidean Hamiltonian constraint for loop quantum gravity ([gr-qc/9606090](https://arxiv.org/abs/gr-qc/9606090)). Thiemann proved that it has self-adjoint extensions and conjectured that there is only one (end of Section 3.2.2). This paper proves the conjecture for the operator with one fixed arc for each pair of edges at a vertex. A rule of this kind is needed for the operator to be symmetric (Section 5.1).

## Results
- **Theorem 1.** For every real lapse function the operator is essentially self-adjoint, on the span of the spin networks between a piecewise analytic graph and the finite graph that the operator can reach from it.
- **Theorem 2.** The same holds on a fixed finite graph for every constraint built from tr(h_a h_s [h_s⁻¹, V]), plus any symmetric term that keeps the edge spins.
- **Theorem 3.** The symmetric scalar constraint of Assanioussi, Lewandowski and Mäkinen ([arXiv:1506.00299](https://arxiv.org/abs/1506.00299), equation (IV.24)), Euclidean plus Lorentzian part, is essentially self-adjoint for every real lapse function.
- **Theorem 4.** So is the operator H + H† of Alesci, Assanioussi, Lewandowski and Mäkinen ([arXiv:1504.02068](https://arxiv.org/abs/1504.02068)) at a point, if its coefficient κ₁ is at most a constant divided by the valence.

## The idea
1. The volume is a square root of a cubic expression in the spins. One holonomy changes this expression by at most a constant times j², so it changes the volume by at most a constant times j. One action of the constraint moves the spins by a bounded amount with a coefficient at most linear in the spins.
2. A cut-off argument of Carleman type shows that such an operator has exactly one self-adjoint extension. In classical terms no spin becomes infinite in a finite time. The criterion itself is known: Carleman for Jacobi matrices, Berezanskii for blocks, M. Falconi ([arXiv:1405.6570](https://arxiv.org/abs/1405.6570), 2015) for Fock spaces, who credits the idea to J. Ginibre and G. Velo (1970). New is the proof that the constraint satisfies it.
3. In Theorems 3 and 4 the spins are fixed and the number of edges at a vertex grows. There one has to count how many loops give the same state after averaging over diffeomorphisms. The count is at most n²(log n)², just small enough.

## What it means
A symmetric operator can have many self-adjoint versions, one, or none. Here there is exactly one. So the spectrum of the operator involves no hidden further choice, and no boundary condition at infinite spin is needed.

## Limits
- The Euclidean part of Thiemann's constraint only, not the Lorentzian constraint.
- Uniqueness of a self-adjoint operator, not a solution of the dynamics. Nothing about zero being in the spectrum, about anomalies, or about the classical limit.
- The choices made in the construction of the operator remain. The constructions of the cited papers are used as stated there.
- Not covered: the dust clock of arXiv:1702.01688 with the inverse volume, a constant κ₁ in Theorem 4, the sum of square roots over several points, and the operators of arXiv:1805.08644 at vertices with three or more edges.

## What a reader should check
The proofs are by hand and are given in full. The parts to read with most care are Section 5.1 (the domain, and the convention for the arcs), Lemma 9 (the vertex estimate) and Section 6 (Lemmas 11 to 14, the count).

## Versions
- **1.2** (24 December 2026): Falconi and Ginibre and Velo are credited for the criterion. The theorems, the proofs, the Lean files and the programs are unchanged.
- **1.3** (24 December 2026): a remark in Thiemann's review of 2001 (gr-qc/0110034, p. 176) on Nelson's analytic vector theorem, and earlier results on small models (arXiv:1006.2451, arXiv:1904.07046), are credited. Theorems, proofs, Lean files and programs are unchanged.
- **1.1** (24 December 2026): proof of the criterion in Lean 4.
- **1.0** (24 December 2026): first version.

## Programs
No proof depends on them. Python 3.9 or newer; the first two need numpy. Each needs about a second, contains a control, and ends with one line `RESULT ALL CHECKS PASSED`. Details are in `programs/README.txt`.

| Program | What it tests |
|---|---|
| `check_vertex_spins.py` | Lemmas 8 and 9 with spin matrices, floating point |
| `check_vertex_group.py` | the operator of Lemma 9 by a second route, with functions on SU(2), compared with the first program |
| `check_criterion.py` | Lemma 5 on Jacobi matrices, floating point |
| `check_counting.py` | Lemmas 11, 12 and 13 on 95 trees with at most eight leaves |

## Status
Not peer reviewed, and nobody outside the project has checked it. The analytic criterion behind the proof (Lemma 5, for complete spaces H_n) is proved in Lean 4 in the folder `lean`, with Mathlib and the three standard axioms only; the workflow builds it and replays it through the kernel. The rest of the proof has not been formalized. AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
