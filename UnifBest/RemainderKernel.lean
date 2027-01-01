module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The periodized remainder kernel in Lemma 9

Summing the two geometric series gives an explicit expression on
a period. To compare the corrected kernel with its value at zero,
factor the difference of the two geometric sums and bound each factor
using elementary estimates for the exponential.
-/

public section

namespace UnifBest
open Real

variable {t z : ℝ}

private theorem kernel_hasSum_nonneg (ht : 0 < t) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    HasSum (fun j : ℤ => exp (-|z + 2 * (j : ℝ)| / t))
      ((exp (-(z / t)) + exp (-2 / t) * exp (z / t)) / (1 - exp (-2 / t))) := by
  let q := exp (-2 / t)
  have hq : q < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ht)
  have hg := hasSum_geometric_of_lt_one (exp_pos _).le hq
  have he : (exp (-(z / t)) + q * exp (z / t)) / (1 - q) =
      exp (-(z / t)) * (1 - q)⁻¹ + q * exp (z / t) * (1 - q)⁻¹ := by
    rw [div_eq_mul_inv, add_mul]
  rw [he]
  apply HasSum.of_nat_of_neg_add_one
  · apply (hg.mul_left _).congr_fun
    intro n
    push_cast
    rw [abs_of_nonneg (by positivity), ← exp_natCast_mul, ← exp_add]
    congr 1
    ring
  · apply (hg.mul_left _).congr_fun
    intro n
    unfold q
    push_cast
    have h : z + 2 * -((n : ℝ) + 1) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_nonpos h, ← exp_natCast_mul, ← exp_add, ← exp_add]
    congr 1
    ring

/-- Sum of the exponential remainder weights over a residue class. -/
theorem remainder_kernel_hasSum (ht : 0 < t) (hz : |z| ≤ 1) :
    HasSum (fun j : ℤ => exp (-|z + 2 * (j : ℝ)| / t))
      ((exp (-(|z| / t)) + exp (-2 / t) * exp (|z| / t)) / (1 - exp (-2 / t))) := by
  have hs := kernel_hasSum_nonneg ht (abs_nonneg z) hz
  rcases abs_choice z with h | h
  · simpa only [h] using hs
  · rw [← (Equiv.neg ℤ).hasSum_iff]
    apply hs.congr_fun
    intro j
    simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, h]
    rw [show -z + 2 * (j : ℝ) = -(z + 2 * -(j : ℝ)) by ring, abs_neg]

theorem remainder_kernel_summable (ht : 0 < t) (hz : |z| ≤ 1) :
    Summable (fun j : ℤ => exp (-|z + 2 * (j : ℝ)| / t)) :=
  (remainder_kernel_hasSum ht hz).summable

private theorem quadratic_neg_exp {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 ≤ 1 - exp (-y) := by
  have he := quadratic_le_exp_of_nonneg hy
  have hn : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (1 - y)]
  have hp : 1 ≤ (1 - y + y ^ 2 / 2) * exp y := by
    linarith only [mul_le_mul_of_nonneg_left he hn, pow_nonneg hy 4]
  rw [exp_neg, le_sub_comm, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hp]

private theorem small_kernel_drop {q y : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 4)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hsmall : q * exp y ≤ 1 / 8) :
    (1 - q) * ((1 - (1 - y) ^ 3) / 3) ≤ (1 - exp (-y)) * (1 - q * exp y) := by
  have h₁ : (1 - q) * (1 - y / 6) ≤ 1 - q * exp y := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-y))
      (mul_nonneg hq (exp_pos y).le)
    rw [mul_assoc q _ (exp (-y)), ← exp_add, add_neg_cancel, exp_zero] at h
    linarith only [h, mul_le_mul_of_nonneg_right hq' hy, mul_le_mul_of_nonneg_right hsmall hy]
  have h₂ : (1 - (1 - y) ^ 3) / 3 ≤ (y - y ^ 2 / 2) * (1 - y / 6) := by
    linarith only [sq_nonneg y, mul_le_mul_of_nonneg_left hy' (sq_nonneg y)]
  have h₃ : 0 ≤ y - y ^ 2 / 2 := by nlinarith
  calc
    _ ≤ (1 - q) * ((y - y ^ 2 / 2) * (1 - y / 6)) :=
      mul_le_mul_of_nonneg_left h₂ (by linarith)
    _ = (y - y ^ 2 / 2) * ((1 - q) * (1 - y / 6)) := by ring
    _ ≤ _ := mul_le_mul (quadratic_neg_exp hy) h₁
      (mul_nonneg (by linarith) (by linarith)) (h₃.trans (quadratic_neg_exp hy))

private theorem large_kernel_drop {q y : ℝ} (hq : 0 ≤ q) (hy : 1 ≤ y)
    (hsmall : q * exp y ≤ 1 / 4) :
    (1 - q) * (1 / 3) ≤ (1 - exp (-y)) * (1 - q * exp y) := by
  have he : exp (-y) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith only [hy, add_one_le_exp y])
  have h : (1 / 2 : ℝ) * (3 / 4) ≤ (1 - exp (-y)) * (1 - q * exp y) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith only [h, hq]

private theorem exp_le_quarter {x : ℝ} (hx : x ≤ -2) : exp x ≤ 1 / 4 := by
  refine (exp_le_exp.mpr hx).trans ?_
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (4 : ℝ) ≤ 1 + 2 + 2 ^ 2 / 2).trans
      (quadratic_le_exp_of_nonneg (by norm_num)))

private theorem exp_le_eighth {x : ℝ} (hx : x ≤ -3) : exp x ≤ 1 / 8 := by
  refine (exp_le_exp.mpr hx).trans ?_
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (8 : ℝ) ≤ 1 + 3 + 3 ^ 2 / 2).trans
      (quadratic_le_exp_of_nonneg (by norm_num)))

/-- After the cubic correction, the periodized kernel is largest at zero. -/
theorem remainder_kernel_le (ht : 0 < t) (ht' : t ≤ 1 / 2) (hz : |z| ≤ 1) :
    (∑' j : ℤ, exp (-|z + 2 * (j : ℝ)| / t)) - (max (1 - |z| / t) 0) ^ 3 / 3 ≤
      (1 + exp (-2 / t)) / (1 - exp (-2 / t)) - 1 / 3 := by
  rw [(remainder_kernel_hasSum ht hz).tsum_eq]
  let q := exp (-2 / t)
  let y := |z| / t
  have hq : 0 < q := exp_pos _
  have hq' : q ≤ 1 / 4 := exp_le_quarter ((div_le_iff₀ ht).mpr (by linarith))
  have hd : 0 < 1 - q := by linarith
  have hy : 0 ≤ y := div_nonneg (abs_nonneg _) ht.le
  have h : (1 - q) * ((1 - (max (1 - y) 0) ^ 3) / 3) ≤
      (1 - exp (-y)) * (1 - q * exp y) := by
    rcases le_total y 1 with hy' | hy'
    · rw [max_eq_left (sub_nonneg.mpr hy')]
      apply small_kernel_drop hq.le hq' hy hy'
      unfold q
      rw [← exp_add]
      exact exp_le_eighth (by linarith only [hy',
        show -2 / t ≤ -4 from (div_le_iff₀ ht).mpr (by linarith)])
    · rw [max_eq_right (sub_nonpos.mpr hy'), zero_pow (by norm_num : 3 ≠ 0), sub_zero]
      apply large_kernel_drop hq.le hy'
      unfold q y
      rw [← exp_add, ← add_div]
      exact exp_le_quarter ((div_le_iff₀ ht).mpr (by linarith))
  have he : exp (-y) * exp y = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  change (exp (-y) + q * exp y) / (1 - q) - max (1 - y) 0 ^ 3 / 3 ≤
    (1 + q) / (1 - q) - 1 / 3
  field_simp
  linarith only [h, congrArg (fun a => q * a) he]

private theorem kernel_shift_ge_one (ht : 0 < t) (ht' : t ≤ 1 / 2) (hz : |z| ≤ 1)
    {j : ℤ} (hj : j ≠ 0) : 1 ≤ |z + 2 * (j : ℝ)| / t := by
  have hi : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have h := abs_sub (z + 2 * (j : ℝ)) z
  rw [add_sub_cancel_left, abs_mul, abs_of_pos two_pos] at h
  rw [le_div_iff₀ ht]
  linarith

/-- On the central period, only the term indexed by zero contributes
to the correction supported on distances less than one. -/
theorem remainder_correction_hasSum (ht : 0 < t) (ht' : t ≤ 1 / 2) (hz : |z| ≤ 1) :
    HasSum (fun j : ℤ => max (1 - |z + 2 * (j : ℝ)| / t) 0 ^ 3)
      (max (1 - |z| / t) 0 ^ 3) := by
  apply (hasSum_ite_eq (0 : ℤ) _).congr_fun
  intro j
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj, max_eq_right (sub_nonpos.mpr (kernel_shift_ge_one ht ht' hz hj))]

/-- Apply the kernel estimate to the signed difference of the two
tail weights in Lemma 9. Beyond the central range the negative tail
vanishes, which also guarantees absolute convergence. -/
theorem remainder_weight_sum_le (ht : 0 < t) (ht' : t ≤ 1 / 2) (hz : |z| ≤ 1)
    {W : ℝ → ℝ} {V : ℝ}
    (hW : ∀ y, 0 ≤ y → W y ≤ 3 / 4 * V * exp (-y) - 1 / 4 * V * max (1 - y) 0 ^ 3)
    (hn : ∀ y, 1 ≤ y → 0 ≤ W y) (hV : 0 ≤ V) :
    Summable (fun j : ℤ => W (|z + 2 * (j : ℝ)| / t)) ∧
    (∑' j : ℤ, W (|z + 2 * (j : ℝ)| / t)) ≤
      3 / 4 * V * ((1 + exp (-2 / t)) / (1 - exp (-2 / t)) - 1 / 3) := by
  have hs := (remainder_kernel_summable ht hz).mul_left (3 / 4 * V)
  have hb (j : ℤ) : W (|z + 2 * (j : ℝ)| / t) ≤
      3 / 4 * V * exp (-|z + 2 * (j : ℝ)| / t) -
        1 / 4 * V * max (1 - |z + 2 * (j : ℝ)| / t) 0 ^ 3 := by
    rw [neg_div]
    exact hW _ (by positivity)
  have hi : Summable (fun j : ℤ => W (|z + 2 * (j : ℝ)| / t)) := by
    apply hs.of_norm_bounded_eventually
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with j hj
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _ (kernel_shift_ge_one ht ht' hz hj))]
    exact (hb j).trans (sub_le_self _ (by positivity))
  refine ⟨hi, ?_⟩
  have hl := (remainder_kernel_summable ht hz).hasSum.mul_left (3 / 4 * V)
  have hr := (remainder_correction_hasSum ht ht' hz).mul_left (1 / 4 * V)
  refine (hasSum_le hb hi.hasSum (hl.sub hr)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (remainder_kernel_le ht ht' hz)
    (show 0 ≤ 3 / 4 * V by positivity))
  exact le_of_eq (by ring)

/-- The resulting scalar coefficient of the variance term. -/
theorem remainder_kernel_coefficient (ht : 0 < t) :
    1 + 3 / 4 * ((1 + exp (-2 / t)) / (1 - exp (-2 / t)) - 1 / 3) =
      3 / (2 * (1 - exp (-2 / t))) := by
  have h : 0 < 1 - exp (-2 / t) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ht))
  generalize exp (-2 / t) = q at h ⊢
  field_simp
  ring

end UnifBest
