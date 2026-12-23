import Mathlib
/-! Carleman's criterion, scalar case.
A Jacobi matrix has a real diagonal a_n and real couplings b_n between the sites n and n+1.
If |b_n| <= c_n with c_n > 0 and the sum of 1/c_n diverges, the equation J phi = z phi with Im z not zero
has no square-summable solution except phi = 0. -/
open Finset
namespace QGCarleman

/-- Numerical core. If t times the partial sums of q is at most c_n e_n in absolute value,
with e summable and the sum of 1/c_n divergent, then q = 0. -/
theorem core {q c e : ℕ → ℝ} {t : ℝ} (ht : t ≠ 0) (hq : ∀ n, 0 ≤ q n) (hc : ∀ n, 0 < c n)
    (hdiv : ¬ Summable fun n => 1 / c n) (he : Summable e)
    (h : ∀ n, |t * ∑ k ∈ range (n + 1), q k| ≤ c n * e n) : ∀ n, q n = 0 := by
  intro N
  by_contra hN
  have hpos : 0 < q N := lt_of_le_of_ne (hq N) (Ne.symm hN)
  have hd : 0 < |t| * q N := mul_pos (abs_pos.2 ht) hpos
  have h1 : ∀ n, |t| * q N ≤ c (n + N) * e (n + N) := fun n => by
    have h2 : q N ≤ ∑ k ∈ range (n + N + 1), q k :=
      single_le_sum (f := q) (fun k _ => hq k) (mem_range.2 (by omega))
    have h3 := h (n + N)
    rw [abs_mul, abs_of_nonneg (hpos.le.trans h2)] at h3
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg t)).trans h3
  have h4 : Summable fun n => 1 / c (n + N) := by
    have h5 : Summable fun n => e (n + N) / (|t| * q N) :=
      ((summable_nat_add_iff (f := e) N).2 he).div_const _
    refine Summable.of_nonneg_of_le (fun n => (one_div_pos.2 (hc _)).le) (fun n => ?_) h5
    show 1 / c (n + N) ≤ e (n + N) / (|t| * q N)
    rw [div_le_div_iff₀ (hc _) hd]
    linarith [h1 n, mul_comm (c (n + N)) (e (n + N))]
  exact hdiv ((summable_nat_add_iff (f := fun n => 1 / c n) N).1 h4)

/-- Summation of the flux balance w_(n+1) = w_n + t q_(n+1). -/
theorem telescope {w q : ℕ → ℝ} {t : ℝ} (e0 : w 0 = t * q 0)
    (e1 : ∀ n, w (n + 1) = w n + t * q (n + 1)) (n : ℕ) :
    t * ∑ k ∈ range (n + 1), q k = w n := by
  induction n with
  | zero => rw [sum_range_succ, sum_range_zero]; linear_combination -e0
  | succ n ih => rw [sum_range_succ]; linear_combination ih - e1 n

theorem mul_le_half_sq (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Carleman's criterion for Jacobi matrices, with a majorant c of the couplings (some b_n may vanish). -/
theorem jacobi {a b c : ℕ → ℝ} {φ : ℕ → ℂ} {z : ℂ} (hz : z.im ≠ 0)
    (hc : ∀ n, 0 < c n) (hbc : ∀ n, |b n| ≤ c n) (hdiv : ¬ Summable fun n => 1 / c n)
    (hφ : Summable fun n => ‖φ n‖ ^ 2)
    (h0 : (a 0 : ℂ) * φ 0 + (b 0 : ℂ) * φ 1 = z * φ 0)
    (h1 : ∀ n, (b n : ℂ) * φ n + (a (n + 1) : ℂ) * φ (n + 1) + (b (n + 1) : ℂ) * φ (n + 2)
      = z * φ (n + 1)) : ∀ n, φ n = 0 := by
  have hsq : ∀ n, ‖φ n‖ ^ 2 = (φ n).re * (φ n).re + (φ n).im * (φ n).im := fun n => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have tel : ∀ n, z.im * ∑ k ∈ range (n + 1), ‖φ k‖ ^ 2
      = b n * ((φ n).re * (φ (n + 1)).im - (φ n).im * (φ (n + 1)).re) := by
    refine telescope (q := fun n => ‖φ n‖ ^ 2)
      (w := fun n => b n * ((φ n).re * (φ (n + 1)).im - (φ n).im * (φ (n + 1)).re)) ?_ ?_
    · show b 0 * ((φ 0).re * (φ 1).im - (φ 0).im * (φ 1).re) = z.im * ‖φ 0‖ ^ 2
      have hr := congrArg Complex.re h0
      have hi := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hr
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at hi
      rw [hsq]
      linear_combination (φ 0).re * hi - (φ 0).im * hr
    · intro n
      show b (n + 1) * ((φ (n + 1)).re * (φ (n + 2)).im - (φ (n + 1)).im * (φ (n + 2)).re)
        = b n * ((φ n).re * (φ (n + 1)).im - (φ n).im * (φ (n + 1)).re)
          + z.im * ‖φ (n + 1)‖ ^ 2
      have hr := congrArg Complex.re (h1 n)
      have hi := congrArg Complex.im (h1 n)
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hr
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at hi
      rw [hsq]
      linear_combination (φ (n + 1)).re * hi - (φ (n + 1)).im * hr
  have hb : ∀ n, |z.im * ∑ k ∈ range (n + 1), ‖φ k‖ ^ 2|
      ≤ c n * ((‖φ n‖ ^ 2 + ‖φ (n + 1)‖ ^ 2) / 2) := fun n => by
    rw [tel n, abs_mul]
    refine mul_le_mul (hbc n) ?_ (abs_nonneg _) (hc n).le
    rw [hsq n, hsq (n + 1), abs_le]
    constructor <;>
      nlinarith [sq_nonneg ((φ n).re + (φ (n + 1)).im), sq_nonneg ((φ n).im - (φ (n + 1)).re),
        sq_nonneg ((φ n).re - (φ (n + 1)).im), sq_nonneg ((φ n).im + (φ (n + 1)).re)]
  have he : Summable fun n => (‖φ n‖ ^ 2 + ‖φ (n + 1)‖ ^ 2) / 2 :=
    (hφ.add ((summable_nat_add_iff (f := fun n => ‖φ n‖ ^ 2) 1).2 hφ)).div_const 2
  have key : ∀ n, ‖φ n‖ ^ 2 = 0 := core hz (fun n => sq_nonneg _) hc hdiv he hb
  exact fun n => norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (key n))

/-- The usual form: nonzero couplings with divergent sum of 1/|b_n|. -/
theorem jacobi_nonzero {a b : ℕ → ℝ} {φ : ℕ → ℂ} {z : ℂ} (hz : z.im ≠ 0)
    (hb : ∀ n, b n ≠ 0) (hdiv : ¬ Summable fun n => 1 / |b n|)
    (hφ : Summable fun n => ‖φ n‖ ^ 2)
    (h0 : (a 0 : ℂ) * φ 0 + (b 0 : ℂ) * φ 1 = z * φ 0)
    (h1 : ∀ n, (b n : ℂ) * φ n + (a (n + 1) : ℂ) * φ (n + 1) + (b (n + 1) : ℂ) * φ (n + 2)
      = z * φ (n + 1)) : ∀ n, φ n = 0 :=
  jacobi (c := fun n => |b n|) hz (fun n => abs_pos.2 (hb n)) (fun _ => le_rfl) hdiv hφ h0 h1

/-- The majorant C (1+n) is admissible. -/
theorem not_summable_linear {C : ℝ} (hC : 0 < C) :
    ¬ Summable fun n : ℕ => 1 / (C * (1 + (n : ℝ))) := by
  intro h
  have h1 : Summable fun n : ℕ => C * (1 / (C * (1 + (n : ℝ)))) := h.mul_left C
  have h2 : (fun n : ℕ => C * (1 / (C * (1 + (n : ℝ))))) = fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) := by
    funext n
    rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℝ) 1, one_div, one_div, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hC.ne', one_mul]
  rw [h2] at h1
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ)) 1).1 h1)

end QGCarleman
