module

public import UnifBest.LambertDerivative
public import UnifBest.Split
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivative bounds from the two Jacobi representations

The first representation gives a logarithmic slope bound, the second a
reciprocal slope bound and monotonicity of the scaled negative derivative.
These suffice for the finite-difference estimates of Lemma 5.
-/

public section

open Real Set Filter
open scoped Topology

namespace UnifBest

variable {r x y : ℝ} {J : ℝ → ℝ}

private theorem hasDerivAt_div_scale (hr : 0 < r) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun z => a / (b * z)) (-(a / (b * r)) / r) r := by
  convert (hasDerivAt_const r a).div ((hasDerivAt_id' r).const_mul b) (by positivity) using 1
  field_simp
  ring

theorem gaussianTerm_hasDerivAt (hr : 0 < r) :
    HasDerivAt gaussianTerm (1 / 3 - 1 / (2 * r)) r := by
  have h := (hasDerivAt_div_scale hr π (show (0 : ℝ) < 4 by norm_num)).log (by positivity)
  convert ((hasDerivAt_id' r).div_const 3).add (h.const_mul (1 / 2)) using 1
  · rfl
  field_simp
  ring

theorem jacobi_first_deriv
    (h₁ : ∀ r, 0 < r → J r = gaussianTerm r - lambert (π ^ 2 / (2 * r)))
    (hr : 0 < r) :
    DifferentiableAt ℝ J r ∧
      -r * deriv J r = 1 / 2 - r / 3 + π ^ 2 / (2 * r) * (-deriv lambert (π ^ 2 / (2 * r))) := by
  have hx : 0 < π ^ 2 / (2 * r) := by positivity
  have h := (lambert_hasDerivAt hx).differentiableAt.hasDerivAt.comp r
    (hasDerivAt_div_scale hr (π ^ 2) (show (0 : ℝ) < 2 by norm_num))
  have hJ := ((gaussianTerm_hasDerivAt hr).sub h).congr_of_eventuallyEq
    (show J =ᶠ[𝓝 r] _ from (eventually_gt_nhds hr).mono h₁)
  refine ⟨hJ.differentiableAt, ?_⟩
  rw [hJ.deriv]
  field_simp
  ring

theorem jacobi_second_deriv
    (h₂ : ∀ r, 0 < r → J r = π ^ 2 / (48 * r) - lambert (8 * r))
    (hr : 0 < r) :
    -(r ^ 2) * deriv J r = π ^ 2 / 48 - ((8 * r) ^ 2 * (-deriv lambert (8 * r))) / 8 := by
  have hx : 0 < 8 * r := by positivity
  have h := (lambert_hasDerivAt hx).differentiableAt.hasDerivAt.comp r
    ((hasDerivAt_id' r).const_mul 8)
  have hJ := ((hasDerivAt_div_scale hr (π ^ 2) (show (0 : ℝ) < 48 by norm_num)).sub h
    ).congr_of_eventuallyEq (show J =ᶠ[𝓝 r] _ from (eventually_gt_nhds hr).mono h₂)
  rw [hJ.deriv]
  field_simp
  ring

private theorem exp_five_lt : exp 5 < 150 := by
  have h : exp 1 < 2.72 := exp_one_lt_d9.trans (by norm_num)
  have h' := pow_lt_pow_left₀ h (exp_pos _).le (by decide : (5 : ℕ) ≠ 0)
  rw [← exp_natCast_mul] at h'
  norm_num at h'
  linarith

private theorem mul_exp_neg_antitone (hx : 1 ≤ x) (hxy : x ≤ y) :
    y * exp (-y) ≤ x * exp (-x) := by
  have hd : y ≤ x * exp (y - x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (y - x)) (by linarith))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hxy)]
  apply le_trans (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
  rw [mul_assoc, ← exp_add, show y - x + -y = -x by ring]

/-- We use the supporting line of the exponential at `-5` on `9/10 < r ≤ 1`.
Below this interval the linear term already suffices. -/
theorem jacobi_small_lower (hr : 0 < r) (hr' : r ≤ 1) :
    1 / 5 < 1 / 2 - r / 3 + π ^ 2 / (2 * r) * exp (-(π ^ 2 / (2 * r))) := by
  have hx : 1 ≤ π ^ 2 / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hr', pi_gt_three]
  have hxy : π ^ 2 / (2 * r) ≤ 5 / r := by
    rw [div_le_div_iff₀ (by positivity) hr]
    have hp : π ^ 2 ≤ 10 := by nlinarith only [pi_pos, pi_lt_d2]
    linarith only [mul_le_mul_of_nonneg_right hp hr.le]
  have h := mul_exp_neg_antitone hx hxy
  rcases le_or_gt r (9 / 10) with he | he
  · have hp : 0 < 5 / r * exp (-(5 / r)) := by positivity
    linarith
  have h₁ : 1 / 30 < 5 * exp (-5) := by
    rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
    linarith only [exp_five_lt]
  have h₂ : 10 * r - 9 ≤ exp (5 - 5 / r) := by
    apply le_trans _ (add_one_le_exp _)
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 10 * r - 5 by linarith)]
  have h₃ : 1 / 30 * (10 * r - 9) < 5 / r * exp (-(5 / r)) := by
    calc
      _ < 5 * exp (-5) * exp (5 - 5 / r) :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₁ h₂ (by linarith) (by positivity)
      _ = 5 * exp (-(5 / r)) := by rw [mul_assoc, ← exp_add, sub_eq_add_neg, neg_add_cancel_left]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hr]; linarith) (exp_pos _).le
  linarith only [h, h₃]

theorem jacobi_scaled_rate_monotone
    (h₂ : ∀ r, 0 < r → J r = π ^ 2 / (48 * r) - lambert (8 * r)) :
    MonotoneOn (fun r => -(r ^ 2) * deriv J r) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' := mem_Ioi.mp hx
  have hy' := mem_Ioi.mp hy
  dsimp only
  rw [jacobi_second_deriv h₂ hx', jacobi_second_deriv h₂ hy']
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply lambert_scaled_rate_antitone
  · exact mem_Ioi.mpr (by positivity)
  · exact mem_Ioi.mpr (by positivity)
  · exact mul_le_mul_of_nonneg_left hxy (by norm_num)

private theorem jacobi_lower_aux
    (h₁ : ∀ r, 0 < r → J r = gaussianTerm r - lambert (π ^ 2 / (2 * r)))
    (hr : 0 < r) (hr' : r ≤ 1) :
    1 / 5 * r < -(r ^ 2) * deriv J r := by
  have hx : 0 < π ^ 2 / (2 * r) := by positivity
  have hl : 1 / 5 < -r * deriv J r := by
    rw [(jacobi_first_deriv h₁ hr).2]
    exact (jacobi_small_lower hr hr').trans_le
      (add_le_add_right (mul_le_mul_of_nonneg_left (exp_le_neg_lambert_deriv hx) hx.le) _)
  linarith only [mul_lt_mul_of_pos_right hl hr]

/-- The two-sided derivative bound used in Lemma 5. -/
theorem jacobi_deriv_bounds
    (h₁ : ∀ r, 0 < r → J r = gaussianTerm r - lambert (π ^ 2 / (2 * r)))
    (h₂ : ∀ r, 0 < r → J r = π ^ 2 / (48 * r) - lambert (8 * r))
    (hr : 0 < r) :
    DifferentiableAt ℝ J r ∧ 1 / 5 * min r 1 < -(r ^ 2) * deriv J r ∧
      -(r ^ 2) * deriv J r ≤ min (r / 2) (π ^ 2 / 48) := by
  obtain ⟨hd, hd₁⟩ := jacobi_first_deriv h₁ hr
  refine ⟨hd, ?_, le_min ?_ ?_⟩
  · have hm : 0 < min r 1 := lt_min hr one_pos
    exact (jacobi_lower_aux h₁ hm (min_le_right _ _)).trans_le
      (jacobi_scaled_rate_monotone h₂ hm hr (min_le_left _ _))
  · have hx : 0 < π ^ 2 / (2 * r) := by positivity
    have hl : π ^ 2 / (2 * r) * (-deriv lambert (π ^ 2 / (2 * r))) ≤ r / 3 := by
      apply le_of_mul_le_mul_left _ hx
      rw [← mul_assoc, ← sq]
      apply (lambert_scaled_rate_le hx).trans_eq
      field_simp
      norm_num
    have hl' : -r * deriv J r ≤ 1 / 2 := by linarith only [hl, hd₁]
    linarith only [mul_le_mul_of_nonneg_right hl' hr.le]
  · rw [jacobi_second_deriv h₂ hr]
    have hl := (exp_pos _).trans_le (exp_le_neg_lambert_deriv (show 0 < 8 * r by positivity))
    exact sub_le_self _ (by positivity)

end UnifBest
