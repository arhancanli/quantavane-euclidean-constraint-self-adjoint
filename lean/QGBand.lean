import QGBlock
/-! Carleman's criterion for block matrices of finite range r: the blocks A m n : H n -> H m vanish for |m-n| > r.
c k is a bound for every block that crosses the bond between k and k+1, that is n <= k < m. -/
open Finset
namespace QGCarleman

/-- Flux through the bond between N and N+1. -/
theorem band_flux {t : ℕ → ℕ → ℝ} {q : ℕ → ℝ} {s : ℝ} {r : ℕ}
    (anti : ∀ m n, t m n = -t n m) (far : ∀ m n, n + r < m → t m n = 0)
    (row : ∀ n, ∑ m ∈ range (n + r + 1), t m n = s * q n) (N : ℕ) :
    s * ∑ k ∈ range (N + 1), q k
      = ∑ n ∈ Ico (N + 1 - r) (N + 1), ∑ j ∈ range r, t (N + 1 + j) n := by
  have h1 : ∀ n ∈ range (N + 1), s * q n = ∑ m ∈ range (N + 1 + r), t m n := by
    intro n hn
    have hn' := mem_range.1 hn
    rw [← row n]
    refine sum_subset (range_subset_range.2 (by omega)) ?_
    intro m _ hm
    have hm' : ¬ m < n + r + 1 := fun h => hm (mem_range.2 h)
    exact far m n (by omega)
  have h2 : ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), t m n = 0 := by
    have h3 : ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), t m n
        = ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), t n m := sum_comm
    have h4 : ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), t n m
        = -∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), t m n := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun m _ => anti n m
    linarith
  have h5 : ∀ n ∈ range (N + 1), ∑ m ∈ range (N + 1 + r), t m n
      = ∑ m ∈ range (N + 1), t m n + ∑ j ∈ range r, t (N + 1 + j) n := fun n _ =>
    sum_range_add (fun m => t m n) (N + 1) r
  rw [mul_sum, sum_congr rfl h1, sum_congr rfl h5, sum_add_distrib, h2, zero_add]
  symm
  refine sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
  · exact mem_range.2 (mem_Ico.1 hn).2
  · refine sum_eq_zero fun j _ => far _ _ ?_
    have a1 := mem_range.1 hn
    have a2 : ¬ (N + 1 - r ≤ n ∧ n < N + 1) := fun h => hn' (mem_Ico.2 h)
    omega

/-- A site at distance at most r from the bond lies in the window of 2r sites. -/
theorem mem_window {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) {N r m : ℕ}
    (h1 : N + 1 - r ≤ m) (h2 : m < N + 1 + r) :
    q m ≤ ∑ i ∈ range (2 * r), q (N + 1 - r + i) := by
  have e : N + 1 - r + (m - (N + 1 - r)) = m := by omega
  have h : q (N + 1 - r + (m - (N + 1 - r))) ≤ ∑ i ∈ range (2 * r), q (N + 1 - r + i) :=
    single_le_sum (f := fun i => q (N + 1 - r + i)) (fun i _ => hq _)
      (mem_range.2 (by omega : m - (N + 1 - r) < 2 * r))
  rwa [e] at h

theorem summable_window {q : ℕ → ℝ} (hs : Summable q) (r : ℕ) :
    Summable fun N => ∑ i ∈ range (2 * r), q (N + 1 - r + i) := by
  refine summable_sum fun i _ => ?_
  have h : Summable fun N => q (N + r + 1 - r + i) := by
    have e : (fun N => q (N + r + 1 - r + i)) = fun N => q (N + (1 + i)) :=
      funext fun N => congrArg q (by omega)
    rw [e]
    exact (summable_nat_add_iff (f := q) (1 + i)).2 hs
  exact (summable_nat_add_iff (f := fun N => q (N + 1 - r + i)) r).1 h

/-- A double sum over at most r sites and r steps. -/
theorem double_sum_le {t : ℕ → ℕ → ℝ} {N r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ n, N + 1 - r ≤ n → n < N + 1 → ∀ j, j < r → |t (N + 1 + j) n| ≤ M) :
    |∑ n ∈ Ico (N + 1 - r) (N + 1), ∑ j ∈ range r, t (N + 1 + j) n| ≤ r * (r * M) := by
  have hcard : ((#(Ico (N + 1 - r) (N + 1)) : ℕ) : ℝ) ≤ r := by
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : N + 1 - (N + 1 - r) ≤ r)
  calc |∑ n ∈ Ico (N + 1 - r) (N + 1), ∑ j ∈ range r, t (N + 1 + j) n|
      ≤ ∑ n ∈ Ico (N + 1 - r) (N + 1), |∑ j ∈ range r, t (N + 1 + j) n| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Ico (N + 1 - r) (N + 1), ∑ j ∈ range r, |t (N + 1 + j) n| :=
        sum_le_sum fun n _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Ico (N + 1 - r) (N + 1), ∑ j ∈ range r, M :=
        sum_le_sum fun n hn => sum_le_sum fun j hj =>
          h n (mem_Ico.1 hn).1 (mem_Ico.1 hn).2 j (mem_range.1 hj)
    _ = (#(Ico (N + 1 - r) (N + 1)) : ℕ) * (r * M) := by
        rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ r * (r * M) := mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg r) hM)

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace 𝕜 (H n)]

/-- Block Carleman criterion, finite range. -/
theorem band {r : ℕ} {A : ∀ m n, H n → H m} {c : ℕ → ℝ} {φ : ∀ n, H n} {z : 𝕜}
    (hz : RCLike.im z ≠ 0) (hc : ∀ n, 0 < c n) (hdiv : ¬ Summable fun n => 1 / c n)
    (hsym : ∀ m n (x : H n) (y : H m), inner 𝕜 (A m n x) y = inner 𝕜 x (A n m y))
    (hfar : ∀ m n (x : H n), n + r < m → A m n x = 0)
    (hbd : ∀ m n k (x : H n), n ≤ k → k < m → ‖A m n x‖ ≤ c k * ‖x‖)
    (hφ : Summable fun n => ‖φ n‖ ^ 2)
    (heq : ∀ n (x : H n), ∑ m ∈ range (n + r + 1), inner 𝕜 (A m n x) (φ m) = z * inner 𝕜 x (φ n)) :
    ∀ n, φ n = 0 := by
  have hq : ∀ n, 0 ≤ ‖φ n‖ ^ 2 := fun n => sq_nonneg _
  have anti : ∀ m n, RCLike.im (inner 𝕜 (A m n (φ n)) (φ m))
      = -RCLike.im (inner 𝕜 (A n m (φ m)) (φ n)) := fun m n => by
    rw [hsym m n (φ n) (φ m)]
    exact im_inner_swap _ _
  have far : ∀ m n, n + r < m → RCLike.im (inner 𝕜 (A m n (φ n)) (φ m)) = 0 := fun m n h => by
    rw [hfar m n (φ n) h, inner_zero_left, map_zero]
  have row : ∀ n, ∑ m ∈ range (n + r + 1), RCLike.im (inner 𝕜 (A m n (φ n)) (φ m))
      = RCLike.im z * ‖φ n‖ ^ 2 := fun n => by
    rw [← im_mul_inner_self, ← heq n (φ n), map_sum]
  have flux := band_flux (t := fun m n => RCLike.im (inner 𝕜 (A m n (φ n)) (φ m)))
    (q := fun n => ‖φ n‖ ^ 2) anti far row
  have hb : ∀ N, |RCLike.im z * ∑ k ∈ range (N + 1), ‖φ k‖ ^ 2|
      ≤ c N * (r * (r * ∑ i ∈ range (2 * r), ‖φ (N + 1 - r + i)‖ ^ 2)) := fun N => by
    have hQ : 0 ≤ ∑ i ∈ range (2 * r), ‖φ (N + 1 - r + i)‖ ^ 2 := sum_nonneg fun i _ => hq _
    have h1 : ∀ n, N + 1 - r ≤ n → n < N + 1 → ∀ j, j < r →
        |RCLike.im (inner 𝕜 (A (N + 1 + j) n (φ n)) (φ (N + 1 + j)))|
          ≤ c N * ∑ i ∈ range (2 * r), ‖φ (N + 1 - r + i)‖ ^ 2 := by
      intro n hn1 hn2 j hj
      have w1 : ‖φ n‖ ^ 2 ≤ ∑ i ∈ range (2 * r), ‖φ (N + 1 - r + i)‖ ^ 2 :=
        mem_window (q := fun n => ‖φ n‖ ^ 2) hq hn1 (by omega)
      have w2 : ‖φ (N + 1 + j)‖ ^ 2 ≤ ∑ i ∈ range (2 * r), ‖φ (N + 1 - r + i)‖ ^ 2 :=
        mem_window (q := fun n => ‖φ n‖ ^ 2) hq (by omega) (by omega)
      have w3 : ‖φ n‖ * ‖φ (N + 1 + j)‖ ≤ ∑ i ∈ range (2 * r), ‖φ (N + 1 - r + i)‖ ^ 2 := by
        have := mul_le_half_sq ‖φ n‖ ‖φ (N + 1 + j)‖
        linarith
      calc |RCLike.im (inner 𝕜 (A (N + 1 + j) n (φ n)) (φ (N + 1 + j)))|
          ≤ ‖inner 𝕜 (A (N + 1 + j) n (φ n)) (φ (N + 1 + j))‖ := RCLike.abs_im_le_norm _
        _ ≤ ‖A (N + 1 + j) n (φ n)‖ * ‖φ (N + 1 + j)‖ := norm_inner_le_norm _ _
        _ ≤ c N * ‖φ n‖ * ‖φ (N + 1 + j)‖ :=
            mul_le_mul_of_nonneg_right (hbd _ n N _ (by omega) (by omega)) (norm_nonneg _)
        _ = c N * (‖φ n‖ * ‖φ (N + 1 + j)‖) := mul_assoc _ _ _
        _ ≤ c N * ∑ i ∈ range (2 * r), ‖φ (N + 1 - r + i)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left w3 (hc N).le
    have h2 := double_sum_le (t := fun m n => RCLike.im (inner 𝕜 (A m n (φ n)) (φ m)))
      (mul_nonneg (hc N).le hQ) h1
    have h3 : RCLike.im z * ∑ k ∈ range (N + 1), ‖φ k‖ ^ 2
        = ∑ n ∈ Ico (N + 1 - r) (N + 1), ∑ j ∈ range r,
          RCLike.im (inner 𝕜 (A (N + 1 + j) n (φ n)) (φ (N + 1 + j))) := flux N
    rw [h3]
    refine h2.trans (le_of_eq ?_)
    ring
  have he : Summable fun N =>
      (r : ℝ) * ((r : ℝ) * ∑ i ∈ range (2 * r), ‖φ (N + 1 - r + i)‖ ^ 2) :=
    ((summable_window (q := fun n => ‖φ n‖ ^ 2) hφ r).mul_left (r : ℝ)).mul_left (r : ℝ)
  have key : ∀ n, ‖φ n‖ ^ 2 = 0 := core hz hq hc hdiv he hb
  exact fun n => norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (key n))

/-- The form with a non-decreasing bound c(min(m,n)) of the blocks with m different from n. -/
theorem band_monotone {r : ℕ} {A : ∀ m n, H n → H m} {c : ℕ → ℝ} {φ : ∀ n, H n} {z : 𝕜}
    (hz : RCLike.im z ≠ 0) (hc : ∀ n, 0 < c n) (hmono : Monotone c)
    (hdiv : ¬ Summable fun n => 1 / c n)
    (hsym : ∀ m n (x : H n) (y : H m), inner 𝕜 (A m n x) y = inner 𝕜 x (A n m y))
    (hfar : ∀ m n (x : H n), n + r < m → A m n x = 0)
    (hbd : ∀ m n (x : H n), n < m → ‖A m n x‖ ≤ c n * ‖x‖)
    (hφ : Summable fun n => ‖φ n‖ ^ 2)
    (heq : ∀ n (x : H n), ∑ m ∈ range (n + r + 1), inner 𝕜 (A m n x) (φ m) = z * inner 𝕜 x (φ n)) :
    ∀ n, φ n = 0 :=
  band hz hc hdiv hsym hfar
    (fun m n _ x h1 h2 => (hbd m n x (lt_of_le_of_lt h1 h2)).trans
      (mul_le_mul_of_nonneg_right (hmono h1) (norm_nonneg _))) hφ heq

end QGCarleman
