import QGBand
import QGCriterion
/-! Essential self-adjointness on a Hilbert sum.
lp H 2 is the Hilbert sum of the complex Hilbert spaces H n, lp.single 2 n x is the vector x placed in H n.
The domain is the algebraic sum. The matrix element of T from H n to H m is the map x -> (T (single n x)) m. -/
namespace QGCarleman
variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]

variable (H) in
/-- The algebraic sum of the spaces H n inside their Hilbert sum. -/
noncomputable def algSum : Submodule ℂ (lp H 2) :=
  Submodule.span ℂ {f | ∃ (n : ℕ) (x : H n), lp.single 2 n x = f}

theorem single_mem (n : ℕ) (x : H n) : (lp.single 2 n x : lp H 2) ∈ algSum H :=
  Submodule.subset_span ⟨n, x, rfl⟩

theorem summable_sq (φ : lp H 2) : Summable fun n => ‖φ n‖ ^ 2 := by
  have h := (lp.summable_inner (𝕜 := ℂ) φ φ).norm
  have e : (fun n => ‖φ n‖ ^ 2) = fun n => ‖inner ℂ (φ n) (φ n)‖ :=
    funext fun n => (norm_inner_self_eq (𝕜 := ℂ) (φ n)).symm
  rw [e]
  exact h

/-- The equation (T x, phi) = z (x, phi) on the algebraic sum has only the solution phi = 0. -/
theorem deficiency_zero {T : lp H 2 →ₗ.[ℂ] lp H 2} (hdom : T.domain = algSum H)
    (hs : T.IsFormalAdjoint T) {r : ℕ} {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (hdiv : ¬ Summable fun n => 1 / c n)
    (hfar : ∀ m n (x : H n) (hx : (lp.single 2 n x : lp H 2) ∈ T.domain), n + r < m →
      (T ⟨lp.single 2 n x, hx⟩ : lp H 2) m = 0)
    (hbd : ∀ m n k (x : H n) (hx : (lp.single 2 n x : lp H 2) ∈ T.domain), n ≤ k → k < m →
      ‖(T ⟨lp.single 2 n x, hx⟩ : lp H 2) m‖ ≤ c k * ‖x‖)
    {z : ℂ} (hz : z.im ≠ 0) (φ : lp H 2)
    (hφ : ∀ x : T.domain, inner ℂ (T x) φ = z * inner ℂ (x : lp H 2) φ) : φ = 0 := by
  have hmem : ∀ n (x : H n), (lp.single 2 n x : lp H 2) ∈ T.domain := fun n x => by
    rw [hdom]; exact single_mem n x
  have hsym : ∀ m n (x : H n) (y : H m),
      inner ℂ ((T ⟨lp.single 2 n x, hmem n x⟩ : lp H 2) m) y
        = inner ℂ x ((T ⟨lp.single 2 m y, hmem m y⟩ : lp H 2) n) := by
    intro m n x y
    have h1 : inner ℂ (T ⟨lp.single 2 n x, hmem n x⟩ : lp H 2) (lp.single 2 m y : lp H 2)
        = inner ℂ (lp.single 2 n x : lp H 2) (T ⟨lp.single 2 m y, hmem m y⟩ : lp H 2) :=
      hs ⟨_, hmem n x⟩ ⟨_, hmem m y⟩
    rwa [lp.inner_single_right, lp.inner_single_left] at h1
  have heq : ∀ n (x : H n), ∑ m ∈ Finset.range (n + r + 1),
      inner ℂ ((T ⟨lp.single 2 n x, hmem n x⟩ : lp H 2) m) (φ m) = z * inner ℂ x (φ n) := by
    intro n x
    have h1 : inner ℂ (T ⟨lp.single 2 n x, hmem n x⟩ : lp H 2) φ
        = z * inner ℂ (lp.single 2 n x : lp H 2) φ := hφ ⟨_, hmem n x⟩
    rw [lp.inner_single_left, lp.inner_eq_tsum] at h1
    rw [← h1]
    refine (tsum_eq_sum fun m hm => ?_).symm
    have hm' : ¬ m < n + r + 1 := fun h => hm (Finset.mem_range.2 h)
    rw [hfar m n x (hmem n x) (by omega), inner_zero_left]
  have h0 : ∀ n, φ n = 0 :=
    band (𝕜 := ℂ) (r := r) (A := fun m n x => (T ⟨lp.single 2 n x, hmem n x⟩ : lp H 2) m)
      (φ := fun n => φ n) (z := z) hz hc hdiv hsym (fun m n x h => hfar m n x (hmem n x) h)
      (fun m n k x h1 h2 => hbd m n k x (hmem n x) h1 h2) (summable_sq φ) heq
  exact lp.ext (funext h0)

variable [∀ n, CompleteSpace (H n)]

theorem dense_algSum : Dense (algSum H : Set (lp H 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  have h : ∀ n, f n = 0 := fun n => by
    have h1 : inner ℂ (lp.single 2 n (f n) : lp H 2) f = 0 :=
      (Submodule.mem_orthogonal _ _).1 hf _ (single_mem n (f n))
    rw [lp.inner_single_left] at h1
    exact inner_self_eq_zero.1 h1
  exact lp.ext (funext h)

/-- A symmetric operator on the algebraic sum, of finite range r, whose blocks crossing the bond between
k and k+1 have norm at most c k with divergent sum of 1/c k, is essentially self-adjoint. -/
theorem hilbert_sum {T : lp H 2 →ₗ.[ℂ] lp H 2} (hdom : T.domain = algSum H)
    (hs : T.IsFormalAdjoint T) {r : ℕ} {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (hdiv : ¬ Summable fun n => 1 / c n)
    (hfar : ∀ m n (x : H n) (hx : (lp.single 2 n x : lp H 2) ∈ T.domain), n + r < m →
      (T ⟨lp.single 2 n x, hx⟩ : lp H 2) m = 0)
    (hbd : ∀ m n k (x : H n) (hx : (lp.single 2 n x : lp H 2) ∈ T.domain), n ≤ k → k < m →
      ‖(T ⟨lp.single 2 n x, hx⟩ : lp H 2) m‖ ≤ c k * ‖x‖) :
    EssentiallySelfAdjoint T := by
  refine criterion ?_ hs (deficiency_zero hdom hs hc hdiv hfar hbd ?_)
    (deficiency_zero hdom hs hc hdiv hfar hbd ?_)
  · rw [hdom]; exact dense_algSum
  · rw [Complex.I_im]; exact one_ne_zero
  · rw [Complex.neg_im, Complex.I_im]; exact neg_ne_zero.2 one_ne_zero

/-- The case of linear growth: blocks from H n to H m, m > n, of norm at most C (1+n). -/
theorem hilbert_sum_linear {T : lp H 2 →ₗ.[ℂ] lp H 2} (hdom : T.domain = algSum H)
    (hs : T.IsFormalAdjoint T) {r : ℕ} {C : ℝ} (hC : 0 < C)
    (hfar : ∀ m n (x : H n) (hx : (lp.single 2 n x : lp H 2) ∈ T.domain), n + r < m →
      (T ⟨lp.single 2 n x, hx⟩ : lp H 2) m = 0)
    (hbd : ∀ m n (x : H n) (hx : (lp.single 2 n x : lp H 2) ∈ T.domain), n < m →
      ‖(T ⟨lp.single 2 n x, hx⟩ : lp H 2) m‖ ≤ C * (1 + (n : ℝ)) * ‖x‖) :
    EssentiallySelfAdjoint T := by
  refine hilbert_sum hdom hs (r := r) (c := fun n : ℕ => C * (1 + (n : ℝ)))
    (fun n => mul_pos hC (by positivity)) (not_summable_linear hC) hfar (fun m n k x hx h1 h2 => ?_)
  refine (hbd m n x hx (lt_of_le_of_lt h1 h2)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h3 : (n : ℝ) ≤ k := Nat.cast_le.2 h1
  show C * (1 + (n : ℝ)) ≤ C * (1 + (k : ℝ))
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

end QGCarleman
