import QGCarleman
/-! Carleman's criterion for block Jacobi matrices.
H n are inner product spaces (any dimension, completeness is not needed). D n are the diagonal blocks,
B n : H n -> H (n+1) the off-diagonal blocks and C n : H (n+1) -> H n their adjoints.
The eigenvalue equation is used in weak form: <T x, phi> = z <x, phi> for x in one block.
The inner product is linear in the second argument. -/
open Finset
namespace QGCarleman
variable {𝕜 : Type*} [RCLike 𝕜]

section general
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem im_mul_inner_self (z : 𝕜) (x : E) :
    RCLike.im (z * inner 𝕜 x x) = RCLike.im z * ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow (K := 𝕜), RCLike.im_mul_ofReal]

theorem im_inner_swap (x y : E) : RCLike.im (inner 𝕜 y x) = -RCLike.im (inner 𝕜 x y) := by
  rw [← inner_conj_symm y x, RCLike.conj_im]

theorem im_eq_zero_of_symm {x y : E} (h : inner 𝕜 y x = inner 𝕜 x y) :
    RCLike.im (inner 𝕜 y x) = 0 := by
  have h1 := im_inner_swap (𝕜 := 𝕜) x y
  rw [← h] at h1
  linarith

theorem norm_inner_self_eq (x : E) : ‖inner 𝕜 x x‖ = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

end general

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace 𝕜 (H n)]

/-- Block Carleman criterion. If the norms of the off-diagonal blocks satisfy |B n| <= c n and the sum of
1/c n diverges, then the weak equation T* phi = z phi, Im z not zero, has no square-summable solution
except phi = 0. Nothing is assumed about the size of the diagonal blocks. -/
theorem block {D : ∀ n, H n → H n} {B : ∀ n, H n → H (n + 1)} {C : ∀ n, H (n + 1) → H n}
    {c : ℕ → ℝ} {φ : ∀ n, H n} {z : 𝕜} (hz : RCLike.im z ≠ 0)
    (hc : ∀ n, 0 < c n) (hdiv : ¬ Summable fun n => 1 / c n)
    (hB : ∀ n (x : H n), ‖B n x‖ ≤ c n * ‖x‖)
    (hD : ∀ n (x y : H n), inner 𝕜 (D n x) y = inner 𝕜 x (D n y))
    (hBC : ∀ n (x : H n) (y : H (n + 1)), inner 𝕜 (B n x) y = inner 𝕜 x (C n y))
    (hφ : Summable fun n => ‖φ n‖ ^ 2)
    (h0 : ∀ x : H 0, inner 𝕜 (D 0 x) (φ 0) + inner 𝕜 (B 0 x) (φ (0 + 1)) = z * inner 𝕜 x (φ 0))
    (h1 : ∀ n (x : H (n + 1)), inner 𝕜 (C n x) (φ n) + inner 𝕜 (D (n + 1) x) (φ (n + 1))
      + inner 𝕜 (B (n + 1) x) (φ (n + 1 + 1)) = z * inner 𝕜 x (φ (n + 1))) :
    ∀ n, φ n = 0 := by
  have tel : ∀ n, RCLike.im z * ∑ k ∈ range (n + 1), ‖φ k‖ ^ 2
      = RCLike.im (inner 𝕜 (B n (φ n)) (φ (n + 1))) := by
    refine telescope (q := fun n => ‖φ n‖ ^ 2)
      (w := fun n => RCLike.im (inner 𝕜 (B n (φ n)) (φ (n + 1)))) ?_ ?_
    · show RCLike.im (inner 𝕜 (B 0 (φ 0)) (φ (0 + 1))) = RCLike.im z * ‖φ 0‖ ^ 2
      have h : RCLike.im (inner 𝕜 (D 0 (φ 0)) (φ 0)) + RCLike.im (inner 𝕜 (B 0 (φ 0)) (φ (0 + 1)))
          = RCLike.im z * ‖φ 0‖ ^ 2 := by
        rw [← im_mul_inner_self, ← h0 (φ 0), map_add]
      have h3 : RCLike.im (inner 𝕜 (D 0 (φ 0)) (φ 0)) = 0 := im_eq_zero_of_symm (hD 0 (φ 0) (φ 0))
      linear_combination h - h3
    · intro n
      show RCLike.im (inner 𝕜 (B (n + 1) (φ (n + 1))) (φ (n + 1 + 1)))
        = RCLike.im (inner 𝕜 (B n (φ n)) (φ (n + 1))) + RCLike.im z * ‖φ (n + 1)‖ ^ 2
      have h : RCLike.im (inner 𝕜 (C n (φ (n + 1))) (φ n))
          + RCLike.im (inner 𝕜 (D (n + 1) (φ (n + 1))) (φ (n + 1)))
          + RCLike.im (inner 𝕜 (B (n + 1) (φ (n + 1))) (φ (n + 1 + 1)))
          = RCLike.im z * ‖φ (n + 1)‖ ^ 2 := by
        rw [← im_mul_inner_self, ← h1 n (φ (n + 1)), map_add, map_add]
      have h2 : RCLike.im (inner 𝕜 (C n (φ (n + 1))) (φ n))
          = -RCLike.im (inner 𝕜 (B n (φ n)) (φ (n + 1))) := by
        rw [hBC n (φ n) (φ (n + 1))]
        exact im_inner_swap _ _
      have h3 : RCLike.im (inner 𝕜 (D (n + 1) (φ (n + 1))) (φ (n + 1))) = 0 :=
        im_eq_zero_of_symm (hD (n + 1) (φ (n + 1)) (φ (n + 1)))
      linear_combination h - h2 - h3
  have hb : ∀ n, |RCLike.im z * ∑ k ∈ range (n + 1), ‖φ k‖ ^ 2|
      ≤ c n * ((‖φ n‖ ^ 2 + ‖φ (n + 1)‖ ^ 2) / 2) := fun n => by
    rw [tel n]
    calc |RCLike.im (inner 𝕜 (B n (φ n)) (φ (n + 1)))|
        ≤ ‖inner 𝕜 (B n (φ n)) (φ (n + 1))‖ := RCLike.abs_im_le_norm _
      _ ≤ ‖B n (φ n)‖ * ‖φ (n + 1)‖ := norm_inner_le_norm _ _
      _ ≤ c n * ‖φ n‖ * ‖φ (n + 1)‖ := mul_le_mul_of_nonneg_right (hB n _) (norm_nonneg _)
      _ = c n * (‖φ n‖ * ‖φ (n + 1)‖) := mul_assoc _ _ _
      _ ≤ c n * ((‖φ n‖ ^ 2 + ‖φ (n + 1)‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (mul_le_half_sq _ _) (hc n).le
  have he : Summable fun n => (‖φ n‖ ^ 2 + ‖φ (n + 1)‖ ^ 2) / 2 :=
    (hφ.add ((summable_nat_add_iff (f := fun n => ‖φ n‖ ^ 2) 1).2 hφ)).div_const 2
  have key : ∀ n, ‖φ n‖ ^ 2 = 0 := core hz (fun n => sq_nonneg _) hc hdiv he hb
  exact fun n => norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (key n))

end QGCarleman
