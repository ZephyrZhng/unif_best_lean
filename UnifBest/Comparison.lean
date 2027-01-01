module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The two derivative comparisons for Theorem 2

The strict inequality comes from the cubic term of the exponential series.
At the endpoints the series bound is an equality. The coefficient of the
initial slope has the required sign for the first two moments.
-/

public section

namespace UnifBest
open Real

private theorem exp_tail (a : ℝ) :
    HasSum (fun n : ℕ => a ^ (n + 2) / (n + 2).factorial) (exp a - (1 + a)) := by
  have h : HasSum (fun n : ℕ => a ^ n / n.factorial) (exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp a
  simpa [Finset.sum_range_succ] using (hasSum_nat_add_iff' 2).mpr h

/-- Compare the series from degree two on using `y ^ j ≤ y ^ 2`.
The cubic term gives strictness. -/
theorem exp_lt_quadratic {y a : ℝ} (hy : 0 < y) (hy' : y < 1) (ha : 0 < a) :
    exp (y * a) < 1 + y * a + y ^ 2 * (exp a - (1 + a)) := by
  apply sub_lt_iff_lt_add'.mp
  refine hasSum_lt (i := 1) ?_ ?_ (exp_tail (y * a)) ((exp_tail a).mul_left (y ^ 2))
  · intro n
    dsimp only
    rw [mul_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hy.le hy'.le (Nat.le_add_left 2 n)) (by positivity)) (by positivity)
  · rw [mul_pow, ← mul_div_assoc]
    apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr (Nat.factorial_pos _))
    apply mul_lt_mul_of_pos_right _ (by positivity)
    change y ^ 3 < y ^ 2
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) hy'

theorem log_six_lt_two : log 6 < 2 := by
  apply (log_lt_iff_lt_exp (by norm_num)).mpr
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_two_lt_one : log 2 < 1 := by
  apply (log_lt_iff_lt_exp (by norm_num)).mpr
  linarith only [add_one_lt_exp one_ne_zero]

/-- The exponential comparison after dividing the desired bound by its
positive exponential factor. Here `n = k + 1` and `L = log ((k + 1)!)`. -/
theorem tailExponentComparison {x q n L : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hq : q ≤ x * (2 - x)) (hn : 1 < n) (hlo : log n ≤ L) (hhi : L < n - 1) :
    exp ((1 - x) * log n) ≤ n - (n - 1) * q - (x - q) * L ∧
    (0 < x → x < 1 → exp ((1 - x) * log n) < n - (n - 1) * q - (x - q) * L) := by
  have hpos : 0 < n := zero_lt_one.trans hn
  have hbound : 1 + (1 - x) * log n + (1 - x) ^ 2 * (n - (1 + log n)) ≤
      n - (n - 1) * q - (x - q) * L := by
    have hq' := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hhi.le)
    have hL := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx')) (sub_nonneg.mpr hlo)
    linarith only [hq', hL]
  rcases hx.eq_or_lt with rfl | h₀
  · simp only [sub_zero, one_mul, exp_log hpos, lt_self_iff_false,
      false_implies, and_true]
    linarith only [hbound]
  rcases hx'.eq_or_lt with rfl | h₁
  · simp only [sub_self, zero_mul, exp_zero, lt_self_iff_false, false_implies, implies_true,
      and_true]
    linarith only [hbound]
  have h := exp_lt_quadratic (sub_pos.mpr h₁) (sub_lt_self _ h₀) (log_pos hn)
  rw [exp_log hpos] at h
  exact ⟨h.le.trans hbound, fun _ _ => h.trans_le hbound⟩

/-- Multiply the comparison by `exp (x * log (n * b))`, where in the induction
`b = k!` and `n = k + 1`. -/
private theorem derivativeComparison {x q n b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hq : q ≤ x * (2 - x)) (hn : 1 < n) (hb : 1 ≤ b) (hhi : log (n * b) < n - 1) :
    n * exp (x * log b) ≤ exp (x * log (n * b)) *
      (n - (n - 1) * q - (x - q) * log (n * b)) ∧
    (0 < x → x < 1 → n * exp (x * log b) < exp (x * log (n * b)) *
      (n - (n - 1) * q - (x - q) * log (n * b))) := by
  have hn' := zero_lt_one.trans hn
  have hb' := zero_lt_one.trans_le hb
  have hlo := log_le_log hn' (le_mul_of_one_le_right hn'.le hb)
  have h := tailExponentComparison hx hx' hq hn hlo hhi
  have hfactor : n * exp (x * log b) = exp (x * log (n * b)) * exp ((1 - x) * log n) := by
    rw [← exp_add, log_mul hn'.ne' hb'.ne', show x * (log n + log b) + (1 - x) * log n =
      log n + x * log b by ring, exp_add, exp_log hn']
  rw [hfactor]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (exp_pos _).le,
    fun h₀ h₁ => mul_lt_mul_of_pos_left (h.2 h₀ h₁) (exp_pos _)⟩

theorem tailComparison_one {x q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hq : q ≤ x * (2 - x)) :
    2 ≤ exp (x * log 2) * (2 - q - (x - q) * log 2) := by
  have h := derivativeComparison hx hx' hq (n := 2) (b := 1) (by norm_num)
    le_rfl (by norm_num; exact log_two_lt_one)
  norm_num at h
  exact h.1

theorem tailComparison_one_strict {x q : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hq : q ≤ x * (2 - x)) :
    2 < exp (x * log 2) * (2 - q - (x - q) * log 2) := by
  have h := derivativeComparison hx.le hx'.le hq (n := 2) (b := 1) (by norm_num)
    le_rfl (by norm_num; exact log_two_lt_one)
  norm_num at h
  exact h.2 hx hx'

theorem tailComparison_two {x q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hq : q ≤ x * (2 - x)) :
    3 * exp (x * log 2) ≤ exp (x * log 6) * (3 - 2 * q - (x - q) * log 6) := by
  have h := derivativeComparison hx hx' hq (n := 3) (b := 2) (by norm_num)
    (by norm_num) (by norm_num; exact log_six_lt_two)
  norm_num at h
  exact h.1

theorem tailComparison_two_strict {x q : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hq : q ≤ x * (2 - x)) :
    3 * exp (x * log 2) < exp (x * log 6) * (3 - 2 * q - (x - q) * log 6) := by
  have h := derivativeComparison hx.le hx'.le hq (n := 3) (b := 2) (by norm_num)
    (by norm_num) (by norm_num; exact log_six_lt_two)
  norm_num at h
  exact h.2 hx hx'

end UnifBest
