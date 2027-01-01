module

public import UnifBest.Comparison
import Mathlib.Tactic.FieldSimp

/-!
# The exponential series comparison in Lemma 7

After multiplying through by the normalizing factor, the Poisson weights
become the terms of the exponential series. We compare the tails starting
two indices apart and group the exceptional low orders explicitly.
-/

public section

namespace UnifBest
open Real

private noncomputable def rest (b : ℝ) (k : ℕ) : ℝ :=
  exp b - ∑ n ∈ Finset.range k, b ^ n / n.factorial

private theorem rest_sum (b : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => b ^ (n + k) / (n + k).factorial) (rest b k) := by
  apply (hasSum_nat_add_iff' k (f := fun n : ℕ => b ^ n / n.factorial)
    (g := exp b)).mpr
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp b

private theorem rest_step {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ((k : ℝ) + 1) * (k + 2) * rest b (k + 2) ≤ b ^ 2 * rest b k := by
  refine hasSum_le (fun n => ?_) ((rest_sum b (k + 2)).mul_left _)
    ((rest_sum b k).mul_left _)
  rw [← Nat.add_assoc, pow_add, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hf : 0 < ((n + k).factorial : ℝ) := by positivity
  field_simp
  nlinarith [show 0 ≤ (n : ℝ) * k by positivity]

private theorem drop_two {b : ℝ} (hb : 0 < b) :
    b ^ 2 * (exp b - (1 + b)) / 2 ≤
      b ^ 2 * (exp b - 1) - 6 * (exp b - (1 + b + b ^ 2 / 2)) := by
  have h := rest_step hb 2
  norm_num [rest, Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private theorem drop_three {b : ℝ} (hb : 0 < b) :
    6 * b ^ 2 * (exp b - (1 + b + b ^ 2 / 2)) / 7 ≤
      b ^ 2 * (exp b - 1) - 6 * (exp b - (1 + b + b ^ 2 / 2)) := by
  have h := rest_step hb 7
  have h' : 0 ≤ rest b 9 := sub_nonneg.mpr (sum_le_exp_of_nonneg hb.le 9)
  have hs : 42 * rest b 9 ≤ b ^ 2 * rest b 7 := by
    norm_num at h
    linarith
  norm_num [rest, Finset.sum_range_succ, Nat.factorial] at hs
  have hpoly : 0 ≤ 105 - 11 * b - b ^ 2 + b ^ 4 / 48 := by
    linarith only [sq_nonneg (b - 11 / 2), sq_nonneg (b ^ 2 - 48)]
  linarith only [hs, mul_nonneg (pow_nonneg hb.le 4) hpoly]

/-- Both bounds in (43) after substitution of the truncated moments. -/
theorem drop_series {b p : ℝ} (hb : 0 < b) (hp : p = 1 - exp (-b)) :
    max (p * (2 * (1 - (1 + b) * exp (-b)) / p ^ 2) / 4)
      (p ^ 2 * (6 * (1 - (1 + b + b ^ 2 / 2) * exp (-b)) / p ^ 3) / 7) ≤
      1 - p ^ 2 * (6 * (1 - (1 + b + b ^ 2 / 2) * exp (-b)) / p ^ 3) / b ^ 2 := by
  have hp' : 0 < p := by rw [hp]; exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  have he : exp b * exp (-b) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h₁ := mul_le_mul_of_nonneg_right (drop_two hb) (exp_pos (-b)).le
  have h₂ := mul_le_mul_of_nonneg_right (drop_three hb) (exp_pos (-b)).le
  apply max_le
  · field_simp
    rw [hp]
    linarith only [h₁, congrArg (fun x => b ^ 2 * x) he, he]
  · field_simp
    rw [hp]
    linarith only [h₂, congrArg (fun x => b ^ 2 * x) he, he]

end UnifBest
