module

public import UnifBest.Theta
public import UnifBest.Residue
public import UnifBest.Duality
public import UnifBest.CapacityBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The uniform-channel dual certificate (28)–(29)

The dual upper bound is unconditional. The matching lower bound below
only asks for an input producing the proposed output. We recover its
power and optimality from the output law.
-/

@[expose] public section

open MeasureTheory Real InformationTheory
open scoped ENNReal

noncomputable section

namespace UnifBest

def uniformJ (ρ : ℝ) : ℝ :=
  ρ / 3 + (1 / 2) * (∫ s in (-1 : ℝ)..1, log (theta ρ 1 s))

variable {l v u : ℝ} {μ : Measure ℝ}

theorem uniformLoss_average (hl : 0 < l) (hv : 0 < v) (x : ℝ) :
    (∫ z, uniformLoss l v (x + z) ∂uniformLaw v) - l * x ^ 2 = uniformJ (l * v ^ 2) := by
  rw [integral_uniformLaw hv]
  exact uniformLoss_interval hl hv x

theorem uniformLoss_expectation (hl : 0 < l) (hv : 0 < v) :
    (∫ z, uniformLoss l v z ∂uniformLaw v) = uniformJ (l * v ^ 2) := by
  simpa using uniformLoss_average hl hv 0

theorem uniform_symbolCost (hl : 0 < l) (hv : 0 < v) (x : ℝ) :
    symbolCost l (uniformDensity v) (uniformTest l v) x = uniformJ (l * v ^ 2) := by
  have hc : Continuous (fun z => uniformLoss l v (x + z)) :=
    (uniformLoss_continuous hl hv).comp (continuous_const.add continuous_id)
  rw [symbolCost, (uniformDensity_isNoise hv).entropy_of_uniformLaw hv (law_uniformDensity v),
    law_uniformDensity, integral_uniformLaw hv]
  simp only [uniformTest_log hl hv]
  rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, uniformJ, ← uniformLoss_interval hl hv x]
  field_simp
  ring

/-- The KL cost in (29) is the same for every symbol, including those
outside the interval supporting the noise. -/
theorem uniform_dual (hl : 0 < l) (hv : 0 < v) (x : ℝ) :
    klDiv ((uniformLaw v).map (x + ·)) (law (uniformTest l v)) < ⊤ ∧
    (klDiv ((uniformLaw v).map (x + ·)) (law (uniformTest l v))).toReal - l * x ^ 2 =
      uniformJ (l * v ^ 2) := by
  obtain ⟨_, hg⟩ := uniformTest_log_growth hl hv
  have h := (uniformDensity_isNoise hv).symbolCost_eq l (uniformTest_measurable hl hv)
    (uniformTest_pos hl hv) (uniformTest_probability hl hv) hg x
  rw [law_uniformDensity, uniform_symbolCost hl hv] at h
  exact ⟨h.1, h.2.symm⟩

theorem penalized_uniform_le (hl : 0 < l) (hv : 0 < v) :
    penalizedCapacity l (uniformLaw v) ≤ uniformJ (l * v ^ 2) := by
  obtain ⟨_, hg⟩ := uniformTest_log_growth hl hv
  rw [← law_uniformDensity]
  exact (uniformDensity_isNoise hv).penalizedCapacity_le_of_test (uniformTest_measurable hl hv)
    (uniformTest_pos hl hv) (uniformTest_probability hl hv) hg
    (fun x => (uniform_symbolCost hl hv x).le)

/-- At each finite-power input the shortfall from the constant dual
certificate is exactly a divergence of the output. -/
theorem uniform_gap [IsProbabilityMeasure μ] (hl : 0 < l) (hv : 0 < v)
    (hi : Integrable (fun x => x ^ 2) μ) :
    klDiv (outputLaw μ (uniformLaw v)) (law (uniformTest l v)) < ⊤ ∧
    (information μ (uniformLaw v)).toReal - l * (∫ x, x ^ 2 ∂μ) =
      uniformJ (l * v ^ 2) -
        (klDiv (outputLaw μ (uniformLaw v)) (law (uniformTest l v))).toReal := by
  have h := uniformDensity_isNoise hv
  let := h.probability
  let hp := uniformTest_probability hl hv
  have hq := uniformTest_measurable hl hv
  obtain ⟨_, hg⟩ := uniformTest_log_growth hl hv
  have hint := h.integrable_log_test hi hq hg
  obtain ⟨ht, he⟩ := h.klDiv_test hq (uniformTest_pos hl hv) hp hint
  have hc := (IsNoise.symbolCost_integral l h.probability hi hint).2
  simp only [uniform_symbolCost hl hv, integral_const, probReal_univ, one_smul, ← he] at hc
  rw [golden_formula] at ht hc
  rw [law_uniformDensity] at ht hc
  obtain ⟨hi', hd⟩ := ENNReal.add_lt_top.mp ht
  rw [ENNReal.toReal_add hi'.ne hd.ne] at hc
  exact ⟨hd, by linarith only [hc]⟩

/-- Finiteness of output power implies finiteness of input power when
the additive noise has a finite second moment. -/
theorem input_power_of_output [IsProbabilityMeasure μ] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hn : Integrable (fun z => z ^ 2) ν)
    (ho : Integrable (fun y => y ^ 2) (outputLaw μ ν)) :
    Integrable (fun x => x ^ 2) μ := by
  have hd : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (μ.prod ν) :=
    (ho.comp_measurable (show Measurable (Prod.snd : ℝ × ℝ → ℝ) from measurable_snd)).comp_measurable
      (show Measurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) by fun_prop)
  apply (measurePreserving_fst (ν := ν)).integrable_comp (by fun_prop) |>.mp
  refine ((hd.add (hn.comp_snd μ)).const_mul (2 : ℝ)).mono' (by fun_prop) ?_
  refine ae_of_all _ fun p => ?_
  simp only [Function.comp_apply, Pi.add_apply, norm_eq_abs, abs_of_nonneg (sq_nonneg p.1)]
  nlinarith [sq_nonneg (p.1 + 2 * p.2)]

theorem uniform_input_power [IsProbabilityMeasure μ] (hl : 0 < l) (hv : 0 < v)
    (hout : outputLaw μ (uniformLaw v) = law (uniformTest l v)) :
    Integrable (fun x => x ^ 2) μ ∧
    (∫ x, x ^ 2 ∂μ) + v ^ 2 / 3 = uniformQ l v := by
  have h := uniformDensity_isNoise hv
  let := h.probability
  rw [← law_uniformDensity] at hout
  have ho := uniformTest_finitePower hl hv
  rw [← hout] at ho
  have hi := input_power_of_output h.finitePower ho
  refine ⟨hi, ?_⟩
  have he := uniformTest_secondMoment hl hv
  rw [← hout, outputLaw, Measure.snd, jointLaw, Measure.map_map measurable_snd (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at he
  exact (h.output_secondMoment hi).2.symm.trans he

theorem uniform_attaining_info [IsProbabilityMeasure μ] (hl : 0 < l) (hv : 0 < v)
    (hout : outputLaw μ (uniformLaw v) = law (uniformTest l v)) :
    (information μ (uniformLaw v)).toReal - l * (∫ x, x ^ 2 ∂μ) = uniformJ (l * v ^ 2) := by
  let := uniformTest_probability hl hv
  have he := (uniform_gap hl hv (uniform_input_power hl hv hout).1).2
  rwa [hout, klDiv_self, ENNReal.toReal_zero, sub_zero] at he

theorem penalized_uniform_of_output [IsProbabilityMeasure μ] (hl : 0 < l) (hv : 0 < v)
    (hout : outputLaw μ (uniformLaw v) = law (uniformTest l v)) :
    penalizedCapacity l (uniformLaw v) = uniformJ (l * v ^ 2) := by
  have hb := (uniformDensity_isNoise hv).penalizedValues_bddAbove hl
  rw [law_uniformDensity] at hb
  exact le_antisymm (penalized_uniform_le hl hv)
    ((uniform_attaining_info hl hv hout).symm.le.trans
      (le_penalizedCapacity (uniform_input_power hl hv hout).1 hb))

theorem capacity_uniform_of_output [IsProbabilityMeasure μ] (hl : 0 < l) (hv : 0 < v)
    (hout : outputLaw μ (uniformLaw v) = law (uniformTest l v))
    (hp : uniformQ l v = u + v ^ 2 / 3) :
    capacity u (uniformLaw v) = ENNReal.ofReal (l * u + uniformJ (l * v ^ 2)) ∧
    information μ (uniformLaw v) = capacity u (uniformLaw v) := by
  obtain ⟨hi, he⟩ := uniform_input_power hl hv hout
  have hpow := add_right_cancel (he.trans hp)
  have ha : Admissible u μ := ⟨inferInstance, hi, hpow.le⟩
  have hbound := (uniformDensity_isNoise hv).capacity_le_penalizedCapacity hl u
  rw [law_uniformDensity, penalized_uniform_of_output hl hv hout] at hbound
  have heq := uniform_attaining_info hl hv hout
  rw [hpow, sub_eq_iff_eq_add'] at heq
  have hlo : ENNReal.ofReal (l * u + uniformJ (l * v ^ 2)) ≤ information μ (uniformLaw v) := by
    rw [← heq]
    exact ENNReal.ofReal_toReal_le
  have hle := information_le_capacity ha (uniformLaw v)
  exact ⟨le_antisymm hbound (hlo.trans hle), le_antisymm hle (hbound.trans hlo)⟩

end UnifBest
