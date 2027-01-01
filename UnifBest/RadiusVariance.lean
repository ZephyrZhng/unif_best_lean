module

public import UnifBest.TailParameters
import Mathlib.Tactic.Ring

/-!
# Centered level radii for Lemma 9

A plateau of length `1 - t` leaves the fluctuations of the level radius
equal to those of the excess length scaled by `t`.
-/

public section

open MeasureTheory Set

namespace UnifBest

namespace IsNoise

variable {v t : ℝ} {f : ℝ → ℝ} (h : IsNoise v f)
include h

theorem integrable_radius_centered_sq (hhalf : f 0 = 1 / 2) :
    IntegrableOn (fun r => (radius f r - 1) ^ 2) (Ioo (0 : ℝ) 1) := by
  have := level_probability
  have h₁ := (h.integrable_radius_pow hhalf (show 1 ≤ 3 by decide)).integrable
  have h₂ := (h.integrable_radius_pow hhalf (show 2 ≤ 3 by decide)).integrable
  simp only [pow_one] at h₁
  simp_rw [show ∀ x : ℝ, (x - 1) ^ 2 = x ^ 2 + -2 * x + 1 by intro x; ring]
  exact (h₂.fun_add (h₁.const_mul (-2))).fun_add (integrable_const _)

theorem integrable_radius_one_add_cube (hhalf : f 0 = 1 / 2) :
    IntegrableOn (fun r => (radius f r + 1) ^ 3) (Ioo (0 : ℝ) 1) := by
  have := level_probability
  have h₁ := (h.integrable_radius_pow hhalf (show 1 ≤ 3 by decide)).integrable
  have h₂ := (h.integrable_radius_pow hhalf (show 2 ≤ 3 by decide)).integrable
  have h₃ := (h.integrable_radius_pow hhalf (show 3 ≤ 3 by decide)).integrable
  simp only [pow_one] at h₁
  simp_rw [show ∀ x : ℝ, (x + 1) ^ 3 = x ^ 3 + 3 * x ^ 2 + 3 * x + 1 by intro x; ring]
  exact ((h₃.fun_add (h₂.const_mul 3)).fun_add (h₁.const_mul 3)).fun_add (integrable_const _)

theorem variance_radius (hhalf : f 0 = 1 / 2) (ht : 0 < t) (ht' : t ≤ 1)
    (hfa : f (1 - t) = f 0) :
    (∫ r in Ioo (0 : ℝ) 1, (radius f r - 1) ^ 2) = t ^ 2 * excessVariance f t := by
  have := level_probability
  have ha := sub_nonneg.mpr ht'
  have ha' := sub_lt_self (1 : ℝ) ht
  have h₁ := (h.integrable_excessLength_pow hhalf ha ha' hfa (show 0 ≤ 2 by decide)).integrable
  have h₂ := (h.integrable_excessLength_pow hhalf ha ha' hfa (show 1 ≤ 2 by decide)).integrable
  norm_num at h₁ h₂
  have he : (∫ r in Ioo (0 : ℝ) 1, (radius f r - 1) ^ 2) =
      ∫ r in Ioo (0 : ℝ) 1, t ^ 2 *
        (excessLength f (1 - t) r ^ 2 + -2 * excessLength f (1 - t) r + 1) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    simp only [h.radius_eq_excessLength hhalf ha ha' hfa hr]
    ring
  rw [he, integral_const_mul, integral_add (h₂.fun_add (h₁.const_mul _)) (integrable_const _),
    integral_add h₂ (h₁.const_mul _), integral_const_mul, (h.excessLength_moments hhalf ha ha' hfa).1,
    integral_const, probReal_univ, one_smul, excessVariance]
  ring

end IsNoise

end UnifBest
