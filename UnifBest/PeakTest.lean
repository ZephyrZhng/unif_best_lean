module

public import UnifBest.WindowTaylor
public import UnifBest.TailParameters

/-!
# From window averages to the peak comparison

Apply the layer cake identity to the nonnegative loss of the uniform
channel. Uniform control of the expected change in the window then
provides the test-density certificate in Lemma 9.
-/

public section

open Real MeasureTheory Set

namespace UnifBest

private theorem continuous_symmetric_integral {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun b : ℝ => ∫ z in -b..b, g z) := by
  have hi (a b : ℝ) := hg.intervalIntegrable a b (μ := volume)
  have hc := intervalIntegral.continuous_primitive hi 0
  have he (b : ℝ) : (∫ z in -b..b, g z) = (∫ z in (0 : ℝ)..b, g z) -
      (∫ z in (0 : ℝ)..-b, g z) :=
    (intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)).symm
  simp only [he]
  exact hc.sub (hc.comp continuous_neg)

theorem window_continuous {l : ℝ} (hl : 0 < l) (x : ℝ) : Continuous (window l x) := by
  have hc : Continuous (fun z => uniformLoss l 1 (x + z)) :=
    (uniformLoss_continuous hl one_pos).comp (continuous_const.add continuous_id')
  exact continuous_const.mul (continuous_symmetric_integral hc)

namespace IsNoise

variable {v l e C : ℝ} {f : ℝ → ℝ} (h : IsNoise v f)
include h

private theorem lintegral_radius_symmetric (hhalf : f 0 = 1 / 2)
    {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (∫ z in -radius f r..radius f r, g z)) =
      2 * ∫⁻ z, ENNReal.ofReal (g z) ∂law f := by
  let G := fun r => ∫ z in -radius f r..radius f r, g z
  have he (r : ℝ) :
      (∫⁻ z in Icc (-radius f r) (radius f r), ENNReal.ofReal (g z)) = ENNReal.ofReal (G r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrableOn_Icc (ae_of_all _ hn),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (neg_le_self (radius_nonneg f r))]
  have hs := h.lintegral_radius hhalf hg.measurable.ennreal_ofReal
  rw [ENNReal.eq_div_iff (by norm_num) (by simp)] at hs
  simpa only [he] using hs.symm

/-- Real-valued version of (18) for continuous nonnegative tests. -/
theorem integral_radius_of_continuous (hhalf : f 0 = 1 / 2)
    {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    (∫ z, g z ∂law f) = ∫ r in Ioo (0 : ℝ) 1,
      (1 / 2 : ℝ) * ∫ z in -radius f r..radius f r, g z := by
  let G := fun r => ∫ z in -radius f r..radius f r, g z
  have hm : Measurable G := (continuous_symmetric_integral hg).measurable.comp h.measurable_radius
  have hp (r : ℝ) : 0 ≤ G r :=
    intervalIntegral.integral_nonneg_of_forall (neg_le_self (radius_nonneg f r)) hn
  change (∫ z, g z ∂law f) = ∫ r in Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * G r
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hg.aestronglyMeasurable,
    integral_const_mul, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp)
      hm.aestronglyMeasurable]
  unfold G
  rw [h.lintegral_radius_symmetric hhalf hg hn, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  ring

/-- Averaging over the random radius gives the loss under the noise. -/
theorem window_expectation (hhalf : f 0 = 1 / 2) (hl : 0 < l) (x : ℝ) :
    (∫ z, uniformLoss l 1 (x + z) ∂law f) =
      ∫ r in Ioo (0 : ℝ) 1, window l x (radius f r) := by
  have hc : Continuous (fun z => uniformLoss l 1 (x + z)) :=
    (uniformLoss_continuous hl one_pos).comp (continuous_const.add continuous_id')
  exact h.integral_radius_of_continuous hhalf hc (fun _ => uniformLoss_nonneg hl one_pos _)

theorem uniformLoss_shift_integrable (hl : 0 < l) (x : ℝ) :
    Integrable (fun z => uniformLoss l 1 (x + z)) (law f) := by
  have := h.probability
  obtain ⟨_, hg⟩ := uniformTest_log_growth hl one_pos
  have hi := (h.integrable_log_test (μ := Measure.dirac x)
    (integrable_dirac (by simp)) (uniformTest_measurable hl one_pos) hg).prod_right_ae
  rw [ae_dirac_eq] at hi
  have hj : Integrable (fun z => log (uniformTest l 1 (x + z))) (law f) := hi
  have hj' : Integrable (fun z => -log 2 - log (uniformTest l 1 (x + z))) (law f) :=
    (integrable_const _).sub hj
  simpa only [uniformTest_log hl one_pos, mul_one, sub_sub_cancel] using hj'

/-- The random window is integrable for each input symbol. -/
theorem integrable_window (hhalf : f 0 = 1 / 2) (hl : 0 < l) (x : ℝ) :
    IntegrableOn (fun r => window l x (radius f r)) (Ioo (0 : ℝ) 1) := by
  let g := fun z => uniformLoss l 1 (x + z)
  have hg : Continuous g :=
    (uniformLoss_continuous hl one_pos).comp (continuous_const.add continuous_id')
  have hn (z : ℝ) : 0 ≤ g z := uniformLoss_nonneg hl one_pos _
  have hi : Integrable g (law f) := h.uniformLoss_shift_integrable hl x
  let G := fun r => ∫ z in -radius f r..radius f r, g z
  have hm : Measurable G := (continuous_symmetric_integral hg).measurable.comp h.measurable_radius
  have hp (r : ℝ) : 0 ≤ G r :=
    intervalIntegral.integral_nonneg_of_forall (neg_le_self (radius_nonneg f r)) hn
  suffices IntegrableOn G (Ioo (0 : ℝ) 1) from this.integrable.const_mul (1 / 2)
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ hp)).mp
  unfold G
  rw [h.lintegral_radius_symmetric hhalf hg hn,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top

/-- A uniform bound on the expected increment controls the channel
through the same test density at every input symbol. -/
theorem penalized_le_of_window (hhalf : f 0 = 1 / 2) (hl : 0 < l)
    (he : entropy f = log 2 + e)
    (hb : ∀ x, (∫ r in Ioo (0 : ℝ) 1, window l x (radius f r)) ≤ window l x 1 + C) :
    penalizedCapacity l (law f) ≤ uniformJ l - e + C := by
  have := h.probability
  obtain ⟨_, hg⟩ := uniformTest_log_growth hl one_pos
  apply h.penalizedCapacity_le_of_test (uniformTest_measurable hl one_pos)
    (uniformTest_pos hl one_pos) (uniformTest_probability hl one_pos) hg
  intro x
  simp only [symbolCost, uniformTest_log hl one_pos, mul_one]
  rw [integral_sub (integrable_const _) (h.uniformLoss_shift_integrable hl x),
    integral_const, probReal_univ, one_smul, h.window_expectation hhalf hl x, he]
  have hx := hb x
  rw [window_one hl] at hx
  linarith only [hx]

end IsNoise
end UnifBest
