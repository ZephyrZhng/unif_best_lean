module

public import UnifBest.UniformChannel
public import UnifBest.ShiftOrder
import Mathlib.Analysis.Convex.Jensen

/-!
# Tilting the Gaussian test density by a residue weight

The residue of the uniform-channel output is uniform. Multiplication
by a positive function of the absolute residue thus gives a density
with the same total mass as the prescribed weight on one period.
-/

public section

open MeasureTheory Set Real

namespace UnifBest

variable {l c : ℝ} {R : ℝ → ℝ}

/-- Equation (41) replaces the uniform residue density by the radial weight `R`. -/
@[expose] noncomputable def residueTilt (l c : ℝ) (R : ℝ → ℝ) (y : ℝ) : ℝ :=
  2 * c * uniformTest l c y * R |residue c y|

theorem theta_abs_residue (hl : 0 < l) (hc : 0 < c) (y : ℝ) :
    theta l c |residue c y| = theta l c y := by
  obtain ⟨k, hk⟩ := ((residue_eq_iff hc).mp (rfl : residue c y = residue c y)).2
  have hp := (theta_periodic hl hc).zsmul k (residue c y)
  rw [zsmul_eq_mul, ← hk] at hp
  rcases abs_choice (residue c y) with h | h
  · rw [h, hp]
  · rw [h, theta_even l c, hp]

/-- Mass identity without any sign restriction on the continuous weight. -/
theorem residueTilt_integral (hl : 0 < l) (hc : 0 < c) (hR : ContinuousOn R (Icc 0 c)) :
    (∫ y, residueTilt l c R y) = ∫ z in Ico (-c) c, R |z| := by
  let F := fun y => R |residue c y|
  have hp : Function.Periodic F (2 * c) := (residue_periodic hc).comp (fun y => R |y|)
  have hP := uniformTest_probability hl hc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  have hi : Integrable F (law (uniformTest l c)) :=
    Integrable.of_bound (continuous_abs_residue_comp hc hR).aestronglyMeasurable C
      (ae_of_all _ fun y => hC _ (abs_residue_mem hc y))
  have h := uniformTest_integral_periodic hl hc hp hi
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (uniformTest_measurable hl hc).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (neg_le_self hc.le), ← integral_Ico_eq_integral_Ioc] at h
  simp only [ENNReal.toReal_ofReal (uniformTest_pos hl hc _).le, smul_eq_mul] at h
  have he (y : ℝ) : residueTilt l c R y = 2 * c * (uniformTest l c y * F y) :=
    mul_assoc _ _ _
  simp only [he]
  rw [integral_const_mul, h, ← mul_assoc, mul_one_div, div_self (mul_pos two_pos hc).ne',
    one_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
  exact congrArg (fun t => R |t|) (residue_eq_self hc hz)

/-- Positivity, normalization and log-density of the tilted test output. -/
theorem residueTilt_spec (hl : 0 < l) (hc : 0 < c) (hR : ContinuousOn R (Icc 0 c))
    (hpos : ∀ t ∈ Icc 0 c, 0 < R t) :
    Measurable (residueTilt l c R) ∧ (∀ y, 0 < residueTilt l c R y) ∧
    Integrable (residueTilt l c R) ∧
    (∫ y, residueTilt l c R y) = (∫ z in Ico (-c) c, R |z|) ∧
    ∀ y, log (residueTilt l c R y) =
      (log (R |residue c y|) - log (theta l c |residue c y|)) - l * y ^ 2 := by
  have hm := continuous_abs_residue_comp hc hR
  have hr (y : ℝ) := hpos _ (abs_residue_mem hc y)
  have hu (y : ℝ) := mul_pos (mul_pos two_pos hc) (uniformTest_pos hl hc y)
  refine ⟨(measurable_const.mul (uniformTest_measurable hl hc)).mul hm.measurable,
    fun y => mul_pos (hu y) (hr y), ?_, residueTilt_integral hl hc hR, ?_⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
    exact ((uniformTest_integrable hl hc).const_mul (2 * c)).mul_bdd
      hm.aestronglyMeasurable (ae_of_all _ fun y => hC _ (abs_residue_mem hc y))
  · intro y
    rw [residueTilt, log_mul (hu y).ne' (hr y).ne',
      log_mul (mul_pos two_pos hc).ne' (uniformTest_pos hl hc y).ne',
      uniformTest_log hl hc, uniformLoss, theta_abs_residue hl hc]
    ring

/-- Evenness and convexity imply monotonicity on the positive half-line. -/
theorem uniformLoss_mono (hl : 0 < l) (hc : 0 < c) :
    MonotoneOn (uniformLoss l c) (Ici 0) := by
  intro x hx y hy hxy
  have h : x ∈ Icc (-y) y := ⟨(neg_nonpos.mpr hy).trans hx, hxy⟩
  simpa only [uniformLoss_even l c y, max_self] using
    (uniformLoss_convex hl hc).le_max_of_mem_Icc (mem_univ _) (mem_univ _) h

theorem uniformLoss_abs_expectation (hl : 0 < l) (hc : 0 < c) :
    (∫ z, uniformLoss l c |z| ∂uniformLaw c) = uniformJ (l * c ^ 2) := by
  rw [← uniformLoss_expectation hl hc]
  apply integral_congr_ae
  filter_upwards with z
  rcases abs_choice z with h | h
  · rw [h]
  · rw [h, uniformLoss_even l c]

end UnifBest
