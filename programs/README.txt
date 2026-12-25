Programs for "The symmetric Euclidean Hamiltonian constraint of loop quantum gravity is essentially self-adjoint"
(Arhan Canli, Quantavane), version 2.1; programs 1 to 4 are those of version 1.1, the others those of version 2.0

Python 3.9 or newer. python3 -m pip install numpy scipy python-flint. Programs 3 and 4 need no package, program 5 needs python-flint,
program 7 needs scipy, all others numpy only. Run them inside this folder.
The last line is RESULT ALL CHECKS PASSED, or the number of failed checks and an exit code different from zero.
./run_and_check.sh COMMAND runs a program and fails unless this line is in the output and no check failed.
Each program contains a control: a wrong statement that it has to reject. Only Theorem 18 depends on a program, number 5.

1. python3 check_vertex_spins.py
   Floating point. The operator X = V - V' of Lemma 9 with spin matrices, J_K replaced by J_K + T. Equal spins up to 5/2 and
   random cases with three or four edges: the bound of Lemma 8, the quadratic bound for Q' - Q, and that X keeps the spins.
   Control: with |Q| in place of |Q|^(1/2) the bound fails and the growth is faster than linear.
2. python3 check_vertex_group.py
   Floating point. The same operator from the multiplication of functions on SU(2), with Clebsch-Gordan coefficients. It does
   not use the rule J_K -> J_K + T, which is the main step in the proof of Lemma 9. Compared with program 1 for four choices
   of spins. Control: the volume itself and the opposite sign are rejected.
3. python3 check_criterion.py
   Floating point, 20000 steps. Lemma 5 on Jacobi matrices: a_n = n+1, the same with a large diagonal, and (n+1) log(n+3).
   Control: a_n = (n+1)^2, where the sums converge, so that the operator is not essentially self-adjoint.
4. python3 check_counting.py
   Integer arithmetic, except for the logarithm in the bound of Lemma 12. Lemmas 11, 12 and 13 on 95 trees with at most eight
   leaves and 287 pairs of ends of a loop, including loops between tangent edges; for eight leaves every fourth pair is used. Control: without the factor 2^c in the proof of Lemma 13 the bound fails.
5. python3 check_lorentz.py
   Ball arithmetic (Arb), under a second. Encloses the matrix element <1,1| t++ |1,-1> of Section 8 in [3.0404, 3.0542]. The square roots of matrices
   are enclosed by means of Lemma 8. Controls: an element that is zero by symmetry, and the sum with two equal labels, are not certified as non-zero.
6. python3 check_lorentz_limit.py
   Floating point. The matrices t^{ab} of Section 8, written independently of program 5: norm of t^{xx} = 2 x 3.04729.
   Control: the sum with two equal labels vanishes.
7. python3 check_lorentz_finite.py
   Floating point, about three minutes. The volumes at finite j = 300 and 3000, spins (j,j,1/2,1/2), against the limit values 0 and 7.2409 of program 6.
   Control: with the wrong orientation of one triple the limit values are not approached.
8. python3 check_averaged.py
   Section 7.3. Exact arithmetic on a small model with a symmetry of order three: with the weight |Sym(g)| the operators of different vertices
   commute. Control: with weight 1 they do not, and T_v T_w+ = 3 T_w+ T_v. Then, in floating point, the action on the averaged state with spins (1,1,1).
9. python3 check_trees.py
   Floating point. The recursion for M_K in Section 9 against linear algebra on whole trees, and the conditions of Proposition 20 for the example.
   Control: the walk that goes only upwards, where the operator is not essentially self-adjoint.
