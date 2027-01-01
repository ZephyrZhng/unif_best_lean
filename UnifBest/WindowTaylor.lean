module

public import UnifBest.UniformChannel
public import UnifBest.Curvature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Pointwise remainder for the variable-width average in Lemma 9

Translate the change in the left endpoint by one period. The logarithm
of the periodized Gaussian cancels and the quadratic term gives an
explicit polynomial. The remaining integral is centered at the right
endpoint. Two integrations by parts on each side of its center give
the signed quadratic weights in (49).
-/

public section
open MeasureTheory Set

namespace UnifBest

variable {l : ℝ}

/-- The function `A_x` in Lemma 9. -/
@[expose] noncomputable def window (l x b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in -b..b, uniformLoss l 1 (x + y)

section Centered

variable {F : ℝ → ℝ}

/-- The derivative terms from the two sides of the center will cancel. -/
private theorem quadratic_weight_integral (hF : ContDiff ℝ 2 F) (c a : ℝ) :
    (∫ z in a..0, deriv (deriv F) (c + z) * (z - a) ^ 2) =
      deriv F c * a ^ 2 + 2 * F c * a + 2 * ∫ z in a..0, F (c + z) := by
  have hF' : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hF'' : Continuous (deriv (deriv F)) := hF'.continuous_deriv le_rfl
  let g := fun z => deriv F (c + z) * (z - a) ^ 2 - 2 * F (c + z) * (z - a)
  have hg (z : ℝ) : HasDerivAt g (deriv (deriv F) (c + z) * (z - a) ^ 2 - 2 * F (c + z)) z := by
    have h₁ := ((hF.differentiable (by norm_num) (c + z)).hasDerivAt).comp_const_add c z
    have h₂ := ((hF'.differentiable (by norm_num) (c + z)).hasDerivAt).comp_const_add c z
    have h₃ := (hasDerivAt_id' z).sub_const a
    convert (h₂.mul (h₃.pow 2)).sub ((h₁.const_mul 2).mul h₃) using 1
    norm_num
    ring
  have ha : Continuous (fun z => deriv (deriv F) (c + z) * (z - a) ^ 2) := by fun_prop
  have hb : Continuous (fun z => 2 * F (c + z)) := by
    have := hF.continuous
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hg z)
    ((ha.sub hb).intervalIntegrable a 0)
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h
  simp only [g, add_zero, zero_sub, neg_sq, sub_self, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero] at h
  linarith only [h]

private theorem centered_integral_nonneg (hF : ContDiff ℝ 2 F) (c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (∫ z : ℝ, deriv (deriv F) (c + z) * max (d - |z|) 0 ^ 2) =
      2 * (∫ z in -d..d, F (c + z)) - 4 * F c * d := by
  let G := fun z => deriv (deriv F) (c + z) * max (d - |z|) 0 ^ 2
  have hF' : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hF'' : Continuous (deriv (deriv F)) := hF'.continuous_deriv le_rfl
  have hG : Continuous G := by unfold G; fun_prop
  have hsupport : (∫ z in Icc (-d) d, G z) = ∫ z, G z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have h : d ≤ |z| := le_of_not_ge (fun h => hz (abs_le.mp h))
    simp [G, max_eq_right (sub_nonpos.mpr h)]
  have hleft : (∫ z in -d..0, G z) =
      ∫ z in -d..0, deriv (deriv F) (c + z) * (z - -d) ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (neg_nonpos.mpr hd)]
    intro z hz
    dsimp only [G]
    rw [abs_of_nonpos hz.2, max_eq_left (by linarith only [hz.1])]
    ring
  have hright : (∫ z in d..0, G z) =
      ∫ z in d..0, deriv (deriv F) (c + z) * (z - d) ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hd]
    intro z hz
    dsimp only [G]
    rw [abs_of_nonneg hz.1, max_eq_left (sub_nonneg.mpr hz.2)]
    ring
  have hc : Continuous (fun z => F (c + z)) := hF.continuous.comp (continuous_const.add continuous_id')
  change (∫ z, G z) = _
  rw [← hsupport, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hd),
    ← intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable (-d) 0)
      (hG.intervalIntegrable _ d),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-d) 0)
      (hc.intervalIntegrable _ d),
    intervalIntegral.integral_symm d 0, hleft, hright, quadratic_weight_integral hF,
    quadratic_weight_integral hF, intervalIntegral.integral_symm 0 d (f := fun z => F (c + z))]
  ring

private theorem centered_integral (hF : ContDiff ℝ 2 F) (c d : ℝ) :
    (∫ z : ℝ, deriv (deriv F) (c + z) *
      (max (d - |z|) 0 ^ 2 - max (-d - |z|) 0 ^ 2)) =
      2 * (∫ z in -d..d, F (c + z)) - 4 * F c * d := by
  rcases le_total 0 d with hd | hd
  · have he (z : ℝ) : max (-d - |z|) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr ((neg_nonpos.mpr hd).trans (abs_nonneg z)))
    simp only [he, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    exact centered_integral_nonneg hF c hd
  · have he (z : ℝ) : max (d - |z|) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr (hd.trans (abs_nonneg z)))
    simp only [he, zero_pow (by norm_num : 2 ≠ 0), zero_sub, mul_neg, integral_neg]
    rw [centered_integral_nonneg hF c (neg_nonneg.mpr hd), neg_neg,
      intervalIntegral.integral_symm d (-d)]
    ring

end Centered

/-- On moving the left boundary by a period, the logarithmic part of
the loss is unchanged. -/
private theorem left_boundary (hl : 0 < l) (x z : ℝ) :
    uniformLoss l 1 (x - 1 + z) =
      uniformLoss l 1 (x + 1 + z) - 4 * l * (x + z) := by
  have hp := theta_periodic hl zero_lt_one (x - 1 + z)
  rw [show x - 1 + z + 2 * 1 = x + 1 + z by ring] at hp
  rw [uniformLoss, uniformLoss, hp]
  ring

private theorem window_increment (hl : 0 < l) (x d : ℝ) :
    window l x (1 + d) = window l x 1 +
      (1 / 2) * (∫ z in -d..d, uniformLoss l 1 (x + 1 + z)) -
      2 * l * x * d + l * d ^ 2 := by
  let F := uniformLoss l 1
  have hc : Continuous F := uniformLoss_continuous hl zero_lt_one
  have hi (a b : ℝ) := hc.intervalIntegrable a b (μ := volume)
  have hleft : (∫ y in (x + -(1 + d))..(x + -1), F y) =
      (∫ z in -d..0, F (x + 1 + z)) - 4 * l * (x * d - d ^ 2 / 2) := by
    have hl' : (∫ y in (x + -(1 + d))..(x + -1), F y) =
        ∫ z in -d..0, F (x - 1 + z) := by
      rw [intervalIntegral.integral_comp_add_left, show x - 1 + -d = x + -(1 + d) by ring,
        show x - 1 + 0 = x + -1 by ring]
    have h₀ : Continuous (fun z => F (x + 1 + z)) :=
      hc.comp (continuous_const.add continuous_id')
    have h₁ : Continuous (fun z : ℝ => 4 * l * (x + z)) := by fun_prop
    rw [hl']
    have he (z : ℝ) : F (x - 1 + z) = F (x + 1 + z) - 4 * l * (x + z) :=
      left_boundary hl x z
    simp only [he]
    rw [intervalIntegral.integral_sub (h₀.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
        (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      integral_id]
    ring
  have hright : (∫ y in (x + 1)..(x + (1 + d)), F y) = ∫ z in (0 : ℝ)..d, F (x + 1 + z) := by
    rw [intervalIntegral.integral_comp_add_left, add_zero, add_assoc]
  have h₀ : Continuous (fun z => F (x + 1 + z)) := hc.comp (continuous_const.add continuous_id')
  change (1 / 2 : ℝ) * (∫ y in -(1 + d)..1 + d, F (x + y)) =
    1 / 2 * (∫ y in (-1 : ℝ)..1, F (x + y)) + 1 / 2 * (∫ z in -d..d, F (x + 1 + z)) -
      2 * l * x * d + l * d ^ 2
  rw [intervalIntegral.integral_comp_add_left F x, intervalIntegral.integral_comp_add_left F x,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (x + -(1 + d)) (x + -1)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (x + -1) (x + 1))
      (hi _ (x + (1 + d))),
    ← intervalIntegral.integral_add_adjacent_intervals (h₀.intervalIntegrable (-d) 0)
      (h₀.intervalIntegrable _ d), hleft, hright]
  ring

/-- The expansion point is the uniform-channel loss at symbol `x`. -/
theorem window_one (hl : 0 < l) (x : ℝ) :
    window l x 1 = uniformJ l + l * x ^ 2 := by
  have h := uniformLoss_average hl zero_lt_one x
  rw [integral_uniformLaw zero_lt_one, mul_one, one_pow, mul_one] at h
  exact sub_eq_iff_eq_add.mp h

/-- Pointwise Taylor identity underlying (49). The linear coefficient
is independent of the displacement, so it drops out after averaging
over a centered displacement. -/
theorem window_taylor (hl : 0 < l) (x : ℝ) :
    ∃ m : ℝ, ∀ d : ℝ, window l x (1 + d) = window l x 1 + m * d + l * d ^ 2 +
      (1 / 4) * ∫ z : ℝ, curvature l (x + 1 + z) *
        (max (d - |z|) 0 ^ 2 - max (-d - |z|) 0 ^ 2) := by
  refine ⟨uniformLoss l 1 (x + 1) - 2 * l * x, fun d => ?_⟩
  rw [window_increment hl, curvature, centered_integral (loss_contDiff hl)]
  ring

end UnifBest
