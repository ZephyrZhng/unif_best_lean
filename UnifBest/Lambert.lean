module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The logarithmic series in Lemma 5

Indexing begins at zero, so the exponent in the summand is `-(n + 1) * x`.
A geometric majorant gives the loss bound in (36) and justifies termwise
differentiation on a neighborhood of each positive argument.
-/

public section

open Real Set Filter
open scoped Topology

namespace UnifBest

/-- The function `H` in the two Jacobi formulas (37). -/
@[expose] noncomputable def lambert (x : ℝ) : ℝ :=
  ∑' n : ℕ, -Real.log (1 - Real.exp (-((n : ℝ) + 1) * x))

variable {x : ℝ}

theorem lambert_exp_le (hx : 0 < x) (n : ℕ) :
    exp (-((n : ℝ) + 1) * x) ≤ exp (-x) := by
  rw [exp_le_exp]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.le]

theorem lambert_exp_lt_one (hx : 0 < x) (n : ℕ) :
    exp (-((n : ℝ) + 1) * x) < 1 :=
  (lambert_exp_le hx n).trans_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))

theorem lambert_term_pos (hx : 0 < x) (n : ℕ) :
    0 < -log (1 - exp (-((n : ℝ) + 1) * x)) :=
  neg_pos.mpr (log_neg (sub_pos.mpr (lambert_exp_lt_one hx n)) (sub_lt_self _ (exp_pos _)))

theorem lambert_exp_pow (x : ℝ) (n : ℕ) :
    exp (-((n : ℝ) + 1) * x) = exp (-x) ^ (n + 1) := by
  rw [← exp_natCast_mul, Nat.cast_succ, neg_mul, mul_neg]

private theorem term_le (hx : 0 < x) (n : ℕ) :
    -log (1 - exp (-((n : ℝ) + 1) * x)) ≤ exp (-x) ^ (n + 1) / (1 - exp (-x)) := by
  let r := exp (-((n : ℝ) + 1) * x)
  have hr : 0 < 1 - r := sub_pos.mpr (lambert_exp_lt_one hx _)
  have h := log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv] at h
  rw [← lambert_exp_pow]
  refine h.trans ?_
  calc
    (1 - r)⁻¹ - 1 = r / (1 - r) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (exp_pos _).le
      (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))
      (sub_le_sub_left (lambert_exp_le hx n) _)

private theorem hasSum_majorant (hx : 0 < x) :
    HasSum (fun n : ℕ => exp (-x) ^ (n + 1) / (1 - exp (-x)))
      (exp (-x) / (1 - exp (-x)) ^ 2) := by
  have h := hasSum_geometric_of_lt_one (exp_pos (-x)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hr := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  simp only [pow_succ]
  convert ((h.mul_right _).div_const _) using 1
  field_simp

theorem lambert_summable (hx : 0 < x) :
    Summable (fun n : ℕ => -log (1 - exp (-((n : ℝ) + 1) * x))) :=
  (hasSum_majorant hx).summable.of_nonneg_of_le
    (fun n => (lambert_term_pos hx n).le) (term_le hx)

theorem lambert_pos (hx : 0 < x) : 0 < lambert x :=
  (lambert_summable hx).tsum_pos (fun n => (lambert_term_pos hx n).le) 0 (lambert_term_pos hx 0)

theorem lambert_le_exp (hx : 0 < x) :
    lambert x ≤ exp (-x) / (1 - exp (-x)) ^ 2 :=
  hasSum_le (term_le hx) (lambert_summable hx).hasSum (hasSum_majorant hx)

/-- The common expression in (36) and (38). -/
theorem exp_div_sq_eq_sinh (hx : 0 < x) :
    exp (-x) / (1 - exp (-x)) ^ 2 = 1 / (4 * sinh (x / 2) ^ 2) := by
  have hr := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hs := sinh_pos_iff.mpr (half_pos hx)
  rw [div_eq_div_iff (by positivity) (by positivity), sinh_eq,
    show exp (-x) = exp (-(x / 2)) ^ 2 by rw [sq, ← exp_add]; congr 1; ring,
    exp_neg]
  have he := exp_pos (x / 2)
  field_simp
  ring

/-- The bound for the residue loss in (36). -/
theorem lambert_le_sinh (hx : 0 < x) :
    lambert x ≤ 1 / (4 * sinh (x / 2) ^ 2) :=
  (lambert_le_exp hx).trans_eq (exp_div_sq_eq_sinh hx)

end UnifBest
