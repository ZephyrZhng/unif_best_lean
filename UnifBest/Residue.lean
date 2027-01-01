module

public import UnifBest.Extremizers
public import UnifBest.Golden
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Reduction modulo the length of the noise interval

The centered residue takes values in the same half-open interval as the
uniform noise. Testing against indicators permits every input probability
law and does not require a density or finite power.
-/

public section

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace UnifBest

variable {v : ℝ}

/-- Convert a uniform expectation to a normalized Lebesgue integral. -/
theorem integral_uniformLaw (hv : 0 < v) (F : ℝ → ℝ) :
    (∫ z, F z ∂uniformLaw v) = (1 / (2 * v)) * ∫ z in -v..v, F z := by
  rw [← law_uniformDensity, ← (uniformDensity_isNoise hv).integral_mul]
  have h : (fun z => uniformDensity v z * F z) =
      (Icc (-v) v).indicator (fun z => (1 / (2 * v)) * F z) := by
    funext z
    simp [uniformDensity, abs_le, indicator, ite_mul]
  rw [h, integral_indicator measurableSet_Icc, integral_const_mul, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (neg_le_self hv.le)]

/-- Integrating a periodic function against uniform noise eliminates the
input shift. This also applies to measurable indicators of residue sets. -/
theorem integral_uniformLaw_periodic (hv : 0 < v) {F : ℝ → ℝ}
    (hp : Function.Periodic F (2 * v)) (x : ℝ) :
    (∫ z, F (x + z) ∂uniformLaw v) = ∫ z, F z ∂uniformLaw v := by
  rw [integral_uniformLaw hv, integral_uniformLaw hv, intervalIntegral.integral_comp_add_left]
  have he := hp.intervalIntegral_add_eq (x + -v) (-v)
  rw [show x + -v + 2 * v = x + v by ring, show -v + 2 * v = v by ring] at he
  rw [he]

/-- The centered representative modulo `2 * v`. At a tie the representative
is the left endpoint, as stipulated before (9). -/
@[expose] noncomputable def residue (v y : ℝ) : ℝ :=
  y - (⌊(y - -v) / (2 * v)⌋ : ℝ) * (2 * v)

theorem measurable_residue (v : ℝ) : Measurable (residue v) := by
  have hm : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (Int.cast_mono.comp Int.floor_mono).measurable
  exact measurable_id.sub ((hm.comp ((measurable_id.sub measurable_const).div_const _)).mul_const _)

theorem residue_eq_toIcoMod (hv : 0 < v) (y : ℝ) :
    residue v y = toIcoMod (mul_pos two_pos hv) (-v) y := by
  rw [toIcoMod, toIcoDiv_eq_floor, zsmul_eq_mul]
  rfl

theorem residue_eq_iff (hv : 0 < v) {y z : ℝ} :
    residue v y = z ↔ z ∈ Ico (-v) v ∧ ∃ k : ℤ, y = z + k * (2 * v) := by
  rw [residue_eq_toIcoMod hv, toIcoMod_eq_iff, show -v + 2 * v = v by ring]
  simp only [zsmul_eq_mul]

theorem residue_mem (hv : 0 < v) (y : ℝ) : residue v y ∈ Ico (-v) v :=
  ((residue_eq_iff hv).mp rfl).1

theorem residue_eq_self (hv : 0 < v) {y : ℝ} (hy : y ∈ Ico (-v) v) : residue v y = y :=
  (residue_eq_iff hv).mpr ⟨hy, 0, by simp⟩

theorem residue_periodic (hv : 0 < v) : Function.Periodic (residue v) (2 * v) := by
  intro y
  rw [residue_eq_toIcoMod hv, residue_eq_toIcoMod hv, toIcoMod_add_right]

theorem uniformLaw_ae_mem (v : ℝ) : ∀ᵐ z ∂uniformLaw v, z ∈ Ico (-v) v := by
  have hm : Measurable (fun z : ℝ => if -v ≤ z ∧ z < v then 1 / (2 * v) else 0) :=
    Measurable.ite measurableSet_Ico measurable_const measurable_const
  rw [uniformLaw, law, ae_withDensity_iff hm.ennreal_ofReal]
  refine ae_of_all _ fun z hz => ?_
  by_contra h
  exact hz (by simp [show ¬(-v ≤ z ∧ z < v) from h])

/-- Pointwise in the input, reduction modulo the width leaves the
expectation of any test function unchanged. -/
theorem integral_uniformLaw_residue (hv : 0 < v) (F : ℝ → ℝ) (x : ℝ) :
    (∫ z, F (residue v (x + z)) ∂uniformLaw v) = ∫ z, F z ∂uniformLaw v := by
  refine (integral_uniformLaw_periodic hv ((residue_periodic hv).comp F) x).trans ?_
  apply integral_congr_ae
  filter_upwards [uniformLaw_ae_mem v] with z hz
  exact congrArg F (residue_eq_self hv hz)

/-- The residue of the output is uniform, independently of the input law. -/
theorem outputLaw_residue (hv : 0 < v) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (outputLaw μ (uniformLaw v)).map (residue v) = uniformLaw v := by
  let := uniformLaw_probability hv
  let R : ℝ × ℝ → ℝ := fun p => residue v (p.1 + p.2)
  have hm : Measurable R := (measurable_residue v).comp (measurable_fst.add measurable_snd)
  have he : (outputLaw μ (uniformLaw v)).map (residue v) = (μ.prod (uniformLaw v)).map R := by
    unfold outputLaw Measure.snd jointLaw
    rw [Measure.map_map measurable_snd (by fun_prop),
      Measure.map_map (measurable_residue v) (by fun_prop)]
    rfl
  rw [he]
  ext1 s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((μ.prod (uniformLaw v)).map R).real s = (uniformLaw v).real s
  let F := s.indicator (1 : ℝ → ℝ)
  have hi : Integrable F ((μ.prod (uniformLaw v)).map R) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map hm.aemeasurable hi.aestronglyMeasurable]
  change (∫ p, F (R p) ∂μ.prod (uniformLaw v)) = ∫ z, F z ∂uniformLaw v
  rw [integral_prod (fun p => F (R p)) (hi.comp_measurable hm)]
  simp only [R, integral_uniformLaw_residue hv, integral_const, probReal_univ, one_smul]

/-- Equation (9) by data processing. The reference law may be any probability
measure, including the Gaussian used in the paper. -/
theorem residue_loss (hv : 0 < v) (μ τ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure τ] :
    klDiv (uniformLaw v) (τ.map (residue v)) ≤ klDiv (outputLaw μ (uniformLaw v)) τ := by
  let := uniformLaw_probability hv
  have h := klDiv_map_le (outputLaw μ (uniformLaw v)) τ (measurable_residue v)
  rwa [outputLaw_residue hv] at h

end UnifBest
