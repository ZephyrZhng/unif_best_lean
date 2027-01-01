module

public import UnifBest.TestDensity
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Recovering an input law from its distribution function

The noise uses the half-open interval `[-v,v)`. For fixed output `y`,
the contributing inputs therefore form `(y-v,y+v]`. This choice matches
the interval formula for Stieltjes measures exactly, even for atomic inputs.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace UnifBest

variable {v : ℝ} {F g : ℝ → ℝ}

/-- The density of the output for any input distribution and uniform noise. -/
theorem outputLaw_uniform (hv : 0 < v) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    outputLaw μ (uniformLaw v) = law (fun y => μ.real (Ioc (y - v) (y + v)) / (2 * v)) := by
  let u := fun z : ℝ => if -v ≤ z ∧ z < v then 1 / (2 * v) else 0
  have hu : Measurable u := Measurable.ite measurableSet_Ico measurable_const measurable_const
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (u (p.2 - p.1))) := by fun_prop
  change (jointLaw μ (law u)).snd = _
  ext1 s hs
  rw [jointLaw_density μ hu, Measure.snd_apply hs, withDensity_apply _ (measurable_snd hs),
    ← univ_prod, setLIntegral_prod_symm _ hm.aemeasurable, law, withDensity_apply _ hs]
  apply lintegral_congr
  intro y
  rw [Measure.restrict_univ]
  have he : (fun x => ENNReal.ofReal (u (y - x))) =
      (Ioc (y - v) (y + v)).indicator (fun _ => ENNReal.ofReal (1 / (2 * v))) := by
    funext x
    have hitt : -v ≤ y - x ∧ y - x < v ↔ y - v < x ∧ x ≤ y + v := by
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [u, indicator, mem_Ioc, hitt, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
  rw [he, lintegral_indicator_const measurableSet_Ioc, measureReal_def,
    show (μ (Ioc (y - v) (y + v))).toReal / (2 * v) =
      1 / (2 * v) * (μ (Ioc (y - v) (y + v))).toReal by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem outputLaw_uniform_of_cdf (hv : 0 < v) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (_hg : Measurable g) (_hn : ∀ y, 0 ≤ g y)
    (he : ∀ y, μ.real (Ioc (y - v) (y + v)) = 2 * v * g y) :
    outputLaw μ (uniformLaw v) = law g := by
  rw [outputLaw_uniform hv μ]
  congr 1
  funext y
  rw [he, mul_div_cancel_left₀ _ (mul_pos two_pos hv).ne']

/-- A monotone right-continuous solution of the CDF difference equation
constructs an input without assuming a density for it. -/
theorem exists_input_of_rightContinuous_cdf (hv : 0 < v) (hm : Monotone F)
    (hc : ∀ x, ContinuousWithinAt F (Ici x) x)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    (he : ∀ y, F (y + v) - F (y - v) = 2 * v * g y) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ outputLaw μ (uniformLaw v) = law g := by
  let S : StieltjesFunction ℝ := ⟨F, hm, hc⟩
  have hp : IsProbabilityMeasure S.measure := by
    constructor
    rw [S.measure_univ h0 h1, sub_zero, ENNReal.ofReal_one]
  refine ⟨S.measure, hp, ?_⟩
  rw [outputLaw_uniform hv]
  congr 1
  funext y
  have hle : y - v ≤ y + v := by linarith
  rw [measureReal_def, S.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (S.mono hle))]
  change (F (y + v) - F (y - v)) / (2 * v) = g y
  rw [he, mul_div_cancel_left₀ _ (mul_pos two_pos hv).ne']

theorem exists_input_of_cdf (hv : 0 < v) (hm : Monotone F)
    (hc : Continuous F) (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    (he : ∀ y, F (y + v) - F (y - v) = 2 * v * g y) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ outputLaw μ (uniformLaw v) = law g :=
  exists_input_of_rightContinuous_cdf hv hm (fun _ => hc.continuousWithinAt) h0 h1 he

end UnifBest
