import QGHilbertSum
/-! The main statements with all hypotheses written out. The proofs are in the other files. -/
namespace QGStatements

/-- Scalar case: Jacobi matrix with real diagonal a and nonzero real couplings b. -/
theorem jacobi_matrix (a b : ℕ → ℝ) (hb : ∀ n, b n ≠ 0) (hdiv : ¬ Summable fun n => 1 / |b n|)
    (z : ℂ) (hz : z = Complex.I ∨ z = -Complex.I)
    (φ : ℕ → ℂ) (hφ : Summable fun n => ‖φ n‖ ^ 2)
    (h0 : (a 0 : ℂ) * φ 0 + (b 0 : ℂ) * φ 1 = z * φ 0)
    (h1 : ∀ n, (b n : ℂ) * φ n + (a (n + 1) : ℂ) * φ (n + 1) + (b (n + 1) : ℂ) * φ (n + 2)
      = z * φ (n + 1)) : ∀ n, φ n = 0 := by
  refine QGCarleman.jacobi_nonzero (z := z) ?_ hb hdiv hφ h0 h1
  rcases hz with rfl | rfl
  · rw [Complex.I_im]; exact one_ne_zero
  · rw [Complex.neg_im, Complex.I_im]; exact neg_ne_zero.2 one_ne_zero

/-- Block case: D n diagonal blocks, B n and C n mutually adjoint off-diagonal blocks, |B n| <= b n,
the sum of 1/b n divergent, T* phi = z phi in weak form with Im z not zero. -/
theorem block_matrix {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    (D : ∀ n, H n →ₗ[ℂ] H n) (B : ∀ n, H n →ₗ[ℂ] H (n + 1)) (C : ∀ n, H (n + 1) →ₗ[ℂ] H n)
    (hD : ∀ n (x y : H n), inner ℂ (D n x) y = inner ℂ x (D n y))
    (hBC : ∀ n (x : H n) (y : H (n + 1)), inner ℂ (B n x) y = inner ℂ x (C n y))
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hB : ∀ n (x : H n), ‖B n x‖ ≤ b n * ‖x‖)
    (hdiv : ¬ Summable fun n => 1 / b n)
    (z : ℂ) (hz : z.im ≠ 0) (φ : ∀ n, H n) (hφ : Summable fun n => ‖φ n‖ ^ 2)
    (h0 : ∀ x : H 0, inner ℂ (D 0 x) (φ 0) + inner ℂ (B 0 x) (φ (0 + 1)) = z * inner ℂ x (φ 0))
    (h1 : ∀ n (x : H (n + 1)), inner ℂ (C n x) (φ n) + inner ℂ (D (n + 1) x) (φ (n + 1))
      + inner ℂ (B (n + 1) x) (φ (n + 1 + 1)) = z * inner ℂ x (φ (n + 1))) :
    ∀ n, φ n = 0 :=
  QGCarleman.block (D := fun n x => D n x) (B := fun n x => B n x) (C := fun n x => C n x)
    hz hb hdiv hB hD hBC hφ h0 h1

/-- Finite range r and a non-decreasing bound c(min(m,n)) of the blocks with m different from n. -/
theorem finite_range {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    (r : ℕ) (A : ∀ m n, H n →ₗ[ℂ] H m)
    (hsym : ∀ m n (x : H n) (y : H m), inner ℂ (A m n x) y = inner ℂ x (A n m y))
    (hfar : ∀ m n, n + r < m → A m n = 0)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hmono : Monotone c) (hdiv : ¬ Summable fun n => 1 / c n)
    (hbd : ∀ m n (x : H n), n < m → ‖A m n x‖ ≤ c n * ‖x‖)
    (z : ℂ) (hz : z.im ≠ 0) (φ : ∀ n, H n) (hφ : Summable fun n => ‖φ n‖ ^ 2)
    (heq : ∀ n (x : H n),
      ∑ m ∈ Finset.range (n + r + 1), inner ℂ (A m n x) (φ m) = z * inner ℂ x (φ n)) :
    ∀ n, φ n = 0 :=
  QGCarleman.band_monotone (A := fun m n x => A m n x) hz hc hmono hdiv hsym
    (fun m n x h => by rw [hfar m n h, LinearMap.zero_apply]) hbd hφ heq

/-- Basic criterion: a densely defined symmetric operator without solutions of T* phi = i phi and
T* phi = -i phi is closable and its closure is self-adjoint. -/
theorem basic_criterion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →ₗ.[ℂ] E) (hT : Dense (T.domain : Set E))
    (hs : ∀ x y : T.domain, inner ℂ (T x) (y : E) = inner ℂ (x : E) (T y))
    (hp : ∀ φ : E, (∀ x : T.domain, inner ℂ (T x) φ = Complex.I * inner ℂ (x : E) φ) → φ = 0)
    (hm : ∀ φ : E, (∀ x : T.domain, inner ℂ (T x) φ = -Complex.I * inner ℂ (x : E) φ) → φ = 0) :
    T.IsClosable ∧ IsSelfAdjoint T.closure :=
  (QGCarleman.criterion hT hs hp hm).2

/-- Essential self-adjointness on a Hilbert sum: symmetric operator on the algebraic sum of the H n,
range r, blocks crossing the bond between k and k+1 bounded by c k, sum of 1/c k divergent. -/
theorem hilbert_sum {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    [∀ n, CompleteSpace (H n)] (T : lp H 2 →ₗ.[ℂ] lp H 2)
    (hdom : T.domain = Submodule.span ℂ {f | ∃ (n : ℕ) (x : H n), lp.single 2 n x = f})
    (hs : ∀ x y : T.domain, inner ℂ (T x) (y : lp H 2) = inner ℂ (x : lp H 2) (T y))
    (r : ℕ) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hdiv : ¬ Summable fun n => 1 / c n)
    (hfar : ∀ m n (x : H n) (hx : (lp.single 2 n x : lp H 2) ∈ T.domain), n + r < m →
      (T ⟨lp.single 2 n x, hx⟩ : lp H 2) m = 0)
    (hbd : ∀ m n k (x : H n) (hx : (lp.single 2 n x : lp H 2) ∈ T.domain), n ≤ k → k < m →
      ‖(T ⟨lp.single 2 n x, hx⟩ : lp H 2) m‖ ≤ c k * ‖x‖) :
    Dense (T.domain : Set (lp H 2)) ∧ T.IsClosable ∧ IsSelfAdjoint T.closure :=
  QGCarleman.hilbert_sum hdom hs hc hdiv hfar hbd

/-- The same with the linear bound C (1+n) for the blocks from H n to H m, m > n. -/
theorem hilbert_sum_linear {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] (T : lp H 2 →ₗ.[ℂ] lp H 2)
    (hdom : T.domain = Submodule.span ℂ {f | ∃ (n : ℕ) (x : H n), lp.single 2 n x = f})
    (hs : ∀ x y : T.domain, inner ℂ (T x) (y : lp H 2) = inner ℂ (x : lp H 2) (T y))
    (r : ℕ) (C : ℝ) (hC : 0 < C)
    (hfar : ∀ m n (x : H n) (hx : (lp.single 2 n x : lp H 2) ∈ T.domain), n + r < m →
      (T ⟨lp.single 2 n x, hx⟩ : lp H 2) m = 0)
    (hbd : ∀ m n (x : H n) (hx : (lp.single 2 n x : lp H 2) ∈ T.domain), n < m →
      ‖(T ⟨lp.single 2 n x, hx⟩ : lp H 2) m‖ ≤ C * (1 + (n : ℝ)) * ‖x‖) :
    Dense (T.domain : Set (lp H 2)) ∧ T.IsClosable ∧ IsSelfAdjoint T.closure :=
  QGCarleman.hilbert_sum_linear hdom hs hC hfar hbd

end QGStatements
