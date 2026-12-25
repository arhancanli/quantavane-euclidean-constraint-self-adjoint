# The symmetric Euclidean Hamiltonian constraint of loop quantum gravity is essentially self-adjoint

**Arhan Canli** (Quantavane). Preprint, version 2.3, 26 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

In 1996 Thomas Thiemann constructed a symmetric Euclidean Hamiltonian constraint for loop quantum gravity ([gr-qc/9606090](https://arxiv.org/abs/gr-qc/9606090)). Thiemann proved that it has self-adjoint extensions and conjectured that there is only one (end of Section 3.2.2). This paper proves the conjecture for the operator with one fixed arc for each pair of edges at a vertex. A rule of this kind is needed for the operator to be symmetric (Section 5.1). Version 2.0 adds a rule for all other states, the commuting unitary groups for all lapse functions, operators that add a new arc at every action, and a negative result for the Lorentzian part.

**Note added in version 2.1, extended in version 2.2.** This paper is about the Euclidean part H^E. The full constraint T[N] − H^E[N], with the Lorentzian part T, has self-adjoint extensions ([second paper](https://github.com/arhancanli/quantavane-lorentzian-constraint-extensions)), but with the original volume they are not unique at vertices of valence three ([third paper](https://github.com/arhancanli/quantavane-thiemann-constraint-uniqueness)): on every graph that carries gauge invariant states and has a vertex of valence three, with linearly independent tangents and a lapse that is not zero there, both deficiency indices are infinite. The same holds at vertices of any valence whose tangents lie on exactly three linearly independent rays, if triples of edges with dependent tangents are left out of the construction. (If they are kept, we do not know the answer at valence four and more. At valence four these are the vertices at which two edges leave in the same direction.) For vertices whose tangents span space and lie on four or more rays, opposite directions counted separately, the question is answered for one class only, valence four with four edges along a convex quadrilateral, where both indices are infinite ([separate preprint](https://github.com/arhancanli/quantavane-valence-four-constraint)). For the others it remains open.

## Results
- **Theorem 1.** For every real lapse function the operator is essentially self-adjoint, on the span of the spin networks between a piecewise analytic graph and the finite graph that the operator can reach from it.
- **Theorem 2.** The same holds on a fixed finite graph for every constraint built from tr(h_a h_s [h_s⁻¹, V]), plus any symmetric term that keeps the edge spins.
- **Theorem 3.** The symmetric scalar constraint of Assanioussi, Lewandowski and Mäkinen ([arXiv:1506.00299](https://arxiv.org/abs/1506.00299), equation (IV.24)), Euclidean plus Lorentzian part, is essentially self-adjoint for every real lapse function.
- **Theorem 4.** So is the operator H + H† of Alesci, Assanioussi, Lewandowski and Mäkinen ([arXiv:1504.02068](https://arxiv.org/abs/1504.02068)) at a point, if its coefficient κ₁ is at most a constant divided by the valence.

New in version 2.0, numbered after the old theorems and lemmas:
- **Theorem 15.** With a consistent rule for the arcs on all extended graphs, the constraint is essentially self-adjoint on all finite linear combinations of spin networks, for every real lapse function. The unitary groups for different lapse functions commute, U(N)U(M) = U(N+M); in (3.8) of gr-qc/9606090 this is taken for chosen extensions. Sums of squares of the constraints are essentially self-adjoint. On states that carry arcs at other places this is a new definition and not the operator of 1996.
- **Theorem 16.** The same for the operator that adds a new arc at every action, together with its adjoint, on infinitely many graphs (for the commuting groups the choice of the arcs has to be local).
- **Theorem 17.** Essential self-adjointness for the version on states averaged over diffeomorphisms, with the adjoint taken there. Whether operators of different vertices then commute depends on the normalisation of the average (Section 7.3).
- **Theorem 18.** The Lorentzian part T is not bounded relative to the Euclidean part H^E: at a vertex with spins (j,j,1,1) it has size j^(5/2), and H^E at most j^(1/2). So T is not a small perturbation of H^E, and the Kato-Rellich theorem cannot be applied with H^E as the main operator. At vertices of valence three with linearly independent tangents neither T nor T − H^E is essentially self-adjoint ([third paper](https://github.com/arhancanli/quantavane-thiemann-constraint-uniqueness)). For the vertex of Theorem 18, whose four tangents span space and lie on four different rays, this remains open. The proof of Theorem 18 is computer-assisted at one point: a number is enclosed in ball arithmetic, at least 3.040 in absolute value.
- **Theorem 19 and Proposition 20.** Two criteria for operators on trees with coefficients of quadratic growth. There is no application to a constraint yet.

## The idea
1. The volume is a square root of a cubic expression in the spins. One holonomy changes this expression by at most a constant times j², so it changes the volume by at most a constant times j. One action of the constraint moves the spins by a bounded amount with a coefficient at most linear in the spins.
2. A cut-off argument of Carleman type shows that such an operator has exactly one self-adjoint extension. In classical terms no spin becomes infinite in a finite time. The criterion itself is known: Carleman for Jacobi matrices, Berezanskii for blocks, M. Falconi ([arXiv:1405.6570](https://arxiv.org/abs/1405.6570), 2015) for Fock spaces, who credits the idea to J. Ginibre and G. Velo (1970). New is the proof that the constraint satisfies it.
3. In Theorems 3 and 4 the spins are fixed and the number of edges at a vertex grows. There one has to count how many loops give the same state after averaging over diffeomorphisms. The count is at most n²(log n)², just small enough.

## What it means
A symmetric operator can have many self-adjoint versions, one, or none. Here there is exactly one. So the spectrum of the operator involves no hidden further choice, and no boundary condition at infinite spin is needed. The commuting groups of Theorem 15 are a known property of this operator, which acts at each vertex separately, and not a success of the quantization: the classical bracket of two Hamiltonian constraints is a diffeomorphism constraint and not zero.

## Limits
- Essential self-adjointness is shown for the Euclidean part of Thiemann's constraint only. For the Lorentzian part there is only the negative statement of Theorem 18 here, and for the full constraint uniqueness fails at vertices of valence three with linearly independent tangents (see the note above).
- Uniqueness of a self-adjoint operator, not a solution of the dynamics. No physical states, nothing about zero being in the spectrum or about the classical limit, and no classical constraint algebra.
- The choices made in the construction of the operator remain. The constructions of the cited papers are used as stated there.
- Not covered: the dust clock of arXiv:1702.01688 with the inverse volume, a constant κ₁ in Theorem 4, the sum of square roots over several points, and the operators of arXiv:1805.08644 at vertices with three or more edges.

## What a reader should check
The proofs are by hand and are given in full. The parts to read with most care are Section 5.1 (the domain, and the convention for the arcs), Lemma 9 (the vertex estimate), Section 6 (Lemmas 11 to 14, the count), Section 7.1 (the rule for the arcs), the end of Section 7.3 (the normalisation of the average) and Section 8 (the limit of large j).

## Versions
- **2.3** (26 December 2026): Section 1.5 now says what a separate preprint proves about the operator of [arXiv:2003.13622](https://arxiv.org/abs/2003.13622) that keeps the graph, with the volume of Ashtekar and Lewandowski. With its Lorentzian part it has infinitely many self-adjoint extensions on one special graph with four vertices, three of which have their tangents in one plane; for other graphs nothing is proved there about it. Its Euclidean part alone is essentially self-adjoint on every finite graph whose edges have two different end points ([separate preprint](https://github.com/arhancanli/quantavane-graph-preserving-hamiltonian)). Theorems, proofs, their numbers, the Lean files and the programs are unchanged.
- **2.2** (25 December 2026): the sentences that called the uniqueness of the extension of the full constraint open for all graphs with vertices of valence four and more only are made exact, after version 2.0 of the third paper. Theorems, proofs, their numbers, the Lean files and the programs are unchanged.
- **2.1** (25 December 2026): the sentences that called the uniqueness of the extension of the full constraint open are corrected, with references to the two later papers. Theorems, proofs, their numbers, the Lean files and the programs are unchanged.
- **2.0** (24 December 2026): Sections 7, 8 and 9 with Theorems 15 to 19 and Proposition 20, and five programs, are new. The section "What is not covered" is now Section 10. Theorems 1 to 4, Lemmas 5 to 14, their numbers and proofs, and the Lean files are unchanged.
- **1.3** (24 December 2026): a remark in Thiemann's review of 2001 (gr-qc/0110034, p. 176) on Nelson's analytic vector theorem, and earlier results on small models (arXiv:1006.2451, arXiv:1904.07046), are credited. Theorems, proofs, Lean files and programs are unchanged.
- **1.2** (24 December 2026): Falconi and Ginibre and Velo are credited for the criterion. The theorems, the proofs, the Lean files and the programs are unchanged.
- **1.1** (24 December 2026): proof of the criterion in Lean 4.
- **1.0** (24 December 2026): first version.

## Programs
Only Theorem 18 depends on a program, `check_lorentz.py`. Python 3.9 or newer with numpy; `check_lorentz.py` needs python-flint and `check_lorentz_finite.py` needs scipy. Each contains a control and ends with one line `RESULT ALL CHECKS PASSED`, or with an exit code different from zero. Details are in `programs/README.txt`.

| Program | What it does |
|---|---|
| `check_lorentz.py` | Theorem 18: encloses the matrix element (Section 8) with rigorous error bounds, ball arithmetic |
| `check_lorentz_limit.py` | the same matrices in another way, floating point |
| `check_lorentz_finite.py` | the limit formula of Section 8 against finite j, floating point, about three minutes |
| `check_averaged.py` | Section 7.3: commuting operators after averaging, a small model in exact arithmetic, and one norm in floating point |
| `check_trees.py` | Section 9: the recursion and the examples, floating point |
| `check_vertex_spins.py` | Lemmas 8 and 9 with spin matrices, floating point |
| `check_vertex_group.py` | the operator of Lemma 9 by a second route, with functions on SU(2), compared with the first program |
| `check_criterion.py` | Lemma 5 on Jacobi matrices, floating point |
| `check_counting.py` | Lemmas 11, 12 and 13 on 95 trees with at most eight leaves |

## Status
Not peer reviewed, and nobody outside the project has checked it. The analytic criterion behind the proof (Lemma 5, for complete spaces H_n) is proved in Lean 4 in the folder `lean`, with Mathlib and the three standard axioms only; the workflow builds it and replays it through the kernel. The rest of the proof has not been formalized. AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
