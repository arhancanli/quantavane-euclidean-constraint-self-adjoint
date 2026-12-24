Programs for "The symmetric Euclidean Hamiltonian constraint of loop quantum gravity is essentially self-adjoint"
(Arhan Canli, Quantavane), version 1.2; the programs are those of version 1.1

Python 3.9 or newer; the first two programs need numpy (python3 -m pip install numpy). Run them inside this folder.
The last line is RESULT ALL CHECKS PASSED, or the number of failed checks and an exit code different from zero.
./run_and_check.sh COMMAND runs a program and fails unless this line is in the output and no check failed.
Each program contains a control: a wrong statement that it has to reject. No proof depends on the programs.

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
