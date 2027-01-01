module

public import UnifBest.GaussianResidue
public import UnifBest.Attainment
public import UnifBest.UniformChannel
import Mathlib.Tactic.FieldSimp

/-!
# Equality in the residue bound

The likelihood ratio of the uniform channel's test output against the
Gaussian reference is periodic. Thus it is a function of the residue.
Pushing the density through the residue map preserves the entire KL
divergence, including the possible extended value in the general lemma.
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal

namespace UnifBest

/-- A sufficient condition for equality in data processing: the density
relative to the reference measure factors through the observation. -/
theorem klDiv_eq_map_of_density {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : ℝ → ℝ} (hT : Measurable T)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (he : μ = ν.withDensity (fun x => g (T x))) :
    klDiv μ ν = klDiv (μ.map T) (ν.map T) := by
  have hm : μ.map T = (ν.map T).withDensity g := by
    ext1 s hs
    rw [he, Measure.map_apply hT hs, withDensity_apply _ (hT hs),
      withDensity_apply _ hs, setLIntegral_map hs hg hT]
  have ha : μ ≪ ν := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have hd : μ.rnDeriv ν =ᵐ[ν] fun x => g (T x) := by
    rw [he]
    exact Measure.rnDeriv_withDensity _ (hg.comp hT)
  have hd' : (μ.map T).rnDeriv (ν.map T) =ᵐ[ν.map T] g := by
    rw [hm]
    exact Measure.rnDeriv_withDensity _ hg
  rw [klDiv_eq_lintegral_klFun_of_ac ha, klDiv_eq_lintegral_klFun_of_ac (ha.map hT),
    lintegral_map (by fun_prop) hT]
  apply lintegral_congr_ae
  filter_upwards [hd, ae_of_ae_map hT.aemeasurable hd'] with x hx hx'
  rw [hx, hx']

variable {l v : ℝ}

/-- The test density periodizes to the uniform density. -/
theorem uniformTest_residue (hl : 0 < l) (hv : 0 < v) :
    (law (uniformTest l v)).map (residue v) = uniformLaw v := by
  let := uniformTest_probability hl hv
  let := uniformLaw_probability hv
  ext1 s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((law (uniformTest l v)).map (residue v)).real s = (uniformLaw v).real s
  let F := s.indicator (1 : ℝ → ℝ)
  have hi : Integrable F ((law (uniformTest l v)).map (residue v)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have hp := (residue_periodic hv).comp F
  rw [← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map (measurable_residue v).aemeasurable hi.aestronglyMeasurable]
  change (∫ y, (F ∘ residue v) y ∂law (uniformTest l v)) = ∫ z, F z ∂uniformLaw v
  rw [uniformTest_integral_periodic hl hv hp (hi.comp_measurable (measurable_residue v)),
    ← integral_uniformLaw hv]
  apply integral_congr_ae
  filter_upwards [uniformLaw_ae_mem v] with z hz
  exact congrArg F (residue_eq_self hv hz)

/-- The factor `exp (-l * y ^ 2)` cancels pointwise. The remaining ratio
depends only on `residue v y`, including at the half-open endpoints. -/
theorem uniformTest_density_residue (hl : 0 < l) (hv : 0 < v) :
    law (uniformTest l v) = (gaussianReference l).withDensity (fun y =>
      ENNReal.ofReal (√(π / l) / (2 * v * theta l v (residue v y)))) := by
  let s := Real.toNNReal (1 / (2 * l))
  have hs : (s : ℝ) = 1 / (2 * l) := Real.coe_toNNReal _ (by positivity)
  have hs' : 0 < s := NNReal.coe_pos.mp (by rw [hs]; positivity)
  have hr : Measurable (fun y => ENNReal.ofReal
      (√(π / l) / (2 * v * theta l v (residue v y)))) :=
    (measurable_const.div (measurable_const.mul
      ((theta_continuous hl hv).measurable.comp (measurable_residue v)))).ennreal_ofReal
  have he (y : ℝ) : theta l v (residue v y) = theta l v y := by
    obtain ⟨k, hk⟩ := ((residue_eq_iff hv).mp (rfl : residue v y = residue v y)).2
    have hp := (theta_periodic hl hv).zsmul k (residue v y)
    rw [zsmul_eq_mul, ← hk] at hp
    exact hp.symm
  change law (uniformTest l v) = (gaussianReal 0 s).withDensity _
  rw [← gaussian_test_law hs', law, law,
    ← withDensity_mul _ (measurable_gaussianPDFReal 0 s).ennreal_ofReal hr]
  congr 1
  funext y
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (gaussianPDFReal_pos _ _ y hs'.ne').le,
    he, gaussianPDFReal, sub_zero, hs, show 2 * π * (1 / (2 * l)) = π / l by field_simp,
    show -(y ^ 2) / (2 * (1 / (2 * l))) = -l * y ^ 2 by field_simp, uniformTest]
  have ht := theta_pos hl hv y
  have hpos : 0 < √(π / l) := by positivity
  field_simp

/-- Equality in (9) for the output density (25). No input construction
is needed to identify the two divergences. -/
theorem residue_loss_eq (hl : 0 < l) (hv : 0 < v) :
    klDiv (law (uniformTest l v)) (gaussianReference l) =
      klDiv (uniformLaw v) ((gaussianReference l).map (residue v)) := by
  let := uniformTest_probability hl hv
  rw [← uniformTest_residue hl hv]
  exact klDiv_eq_map_of_density (measurable_residue v)
    (g := fun y => ENNReal.ofReal (√(π / l) / (2 * v * theta l v y)))
    (measurable_const.div (measurable_const.mul
      (theta_continuous hl hv).measurable)).ennreal_ofReal
    (uniformTest_density_residue hl hv)

/-- The lower bound is attained by a finite-power input. -/
theorem uniform_outputLoss_eq_residue (hl : 0 < l) (hv : 0 < v) :
    outputLoss l (uniformLaw v) =
      (klDiv (uniformLaw v) ((gaussianReference l).map (residue v))).toReal := by
  obtain ⟨μ, hp, hout⟩ := uniform_output_attained hl hv
  refine le_antisymm ?_ (gaussian_residue_loss_le_outputLoss hl hv)
  have he := outputLoss_le l (uniformLaw v) (uniform_input_power hl hv hout).1
  rwa [hout, residue_loss_eq hl hv] at he

/-- The target inequality (10) is precisely the strict comparison of the
penalized capacities at this multiplier. -/
theorem IsNoise.penalizedCapacity_lt_uniform_iff_residue {f : ℝ → ℝ} (h : IsNoise v f)
    (hl : 0 < l) (hv : 0 < v) :
    penalizedCapacity l (law f) < penalizedCapacity l (uniformLaw v) ↔
      (klDiv (uniformLaw v) ((gaussianReference l).map (residue v))).toReal <
        entropy f - log (2 * v) + outputLoss l (law f) := by
  rw [h.penalizedCapacity_lt_uniform_iff hl hv, uniform_outputLoss_eq_residue hl hv]

end UnifBest
