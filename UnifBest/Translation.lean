module

public import UnifBest.Localization
public import UnifBest.Duality
public import UnifBest.Statements
public import Mathlib.Probability.Moments.Variance
import UnifBest.GaussianTest
import UnifBest.Extremizers

/-!
# Translation of the noise in Theorem 1

Translating the noise adds a constant to the output and leaves the input unchanged.
Data processing in both directions gives invariance of mutual information before
any restriction on the input power. This transfers the centered comparison and
its equality condition to every symmetry center at fixed variance.
-/

public section

open MeasureTheory InformationTheory

namespace UnifBest

private theorem prod_translate (μ ν : Measure ℝ) [SFinite ν] (a : ℝ) :
    μ.prod (ν.map (· + a)) = (μ.prod ν).map (Prod.map id (· + a)) := by
  simpa only [Measure.map_id] using Measure.map_prod_map μ ν measurable_id
    (show Measurable (fun x : ℝ => x + a) by fun_prop)

theorem jointLaw_translate (μ ν : Measure ℝ) [SFinite ν] (a : ℝ) :
    jointLaw μ (ν.map (· + a)) = (jointLaw μ ν).map (Prod.map id (· + a)) := by
  have ht : Measurable (Prod.map (id : ℝ → ℝ) (· + a)) := measurable_id.prodMap (by fun_prop)
  unfold jointLaw
  rw [prod_translate, Measure.map_map (by fun_prop) ht, Measure.map_map ht (by fun_prop)]
  congr 1
  funext p
  simp [add_assoc]

theorem outputLaw_translate (μ ν : Measure ℝ) [SFinite ν] (a : ℝ) :
    outputLaw μ (ν.map (· + a)) = (outputLaw μ ν).map (· + a) := by
  have ht : Measurable (Prod.map (id : ℝ → ℝ) (· + a)) := measurable_id.prodMap (by fun_prop)
  unfold outputLaw Measure.snd
  rw [jointLaw_translate, Measure.map_map measurable_snd ht,
    Measure.map_map (by fun_prop) measurable_snd]
  rfl

private theorem information_translate_le (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (a : ℝ) : information μ (ν.map (· + a)) ≤ information μ ν := by
  have ht : Measurable (Prod.map (id : ℝ → ℝ) (· + a)) := measurable_id.prodMap (by fun_prop)
  have : IsFiniteMeasure (jointLaw μ ν) := by unfold jointLaw; infer_instance
  have : IsFiniteMeasure (outputLaw μ ν) := by unfold outputLaw Measure.snd; infer_instance
  change klDiv (jointLaw μ (ν.map (· + a))) (μ.prod (outputLaw μ (ν.map (· + a)))) ≤ _
  rw [jointLaw_translate, outputLaw_translate, prod_translate]
  exact klDiv_map_le (jointLaw μ ν) (μ.prod (outputLaw μ ν)) ht

/-- Noise translation preserves mutual information for any input law, including
singular laws and inputs of infinite power. -/
theorem information_translate (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : ℝ) : information μ (ν.map (· + a)) = information μ ν := by
  refine le_antisymm (information_translate_le μ ν a) ?_
  have h := information_translate_le μ (ν.map (· + a)) (-a)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa only [Function.comp_def, add_neg_cancel_right, Measure.map_id'] using h

theorem capacity_translate (u : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] (a : ℝ) :
    capacity u (ν.map (· + a)) = capacity u ν := by
  unfold capacity
  refine iSup_congr fun μ => iSup_congr fun hμ => ?_
  have := hμ.probability
  exact information_translate μ ν a

theorem penalizedCapacity_translate (l : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] (a : ℝ) :
    penalizedCapacity l (ν.map (· + a)) = penalizedCapacity l ν := by
  apply congrArg sSup
  ext j
  constructor <;> rintro ⟨μ, hp, hi, h⟩ <;>
    exact ⟨μ, hp, hi, by simpa only [information_translate] using h⟩

/-- Translating a density realizes the pushforward of the original law. -/
theorem law_translate (f : ℝ → ℝ) (a : ℝ) :
    law (fun z => f (z - a)) = (law f).map (· + a) := by
  have hm : MeasurableEmbedding (· + a) := (MeasurableEquiv.addRight a).measurableEmbedding
  ext1 s hs
  rw [law, law, withDensity_apply _ hs, Measure.map_apply hm.measurable hs,
    withDensity_apply _ (hm.measurable hs)]
  conv_lhs =>
    rw [← (measurePreserving_add_right volume a).map_eq, hm.restrict_map, hm.lintegral_map]
  simp only [add_sub_cancel_right]

theorem uniformLaw_translate (v a : ℝ) :
    (uniformLaw v).map (· + a) =
      law (fun z => if a - v ≤ z ∧ z < a + v then 1 / (2 * v) else 0) := by
  rw [uniformLaw, ← law_translate]
  congr 1
  funext z
  simp only [show -v ≤ z - a ↔ a - v ≤ z by constructor <;> intro <;> linarith,
    show z - a < v ↔ z < a + v by constructor <;> intro <;> linarith]

variable {u v : ℝ} {f : ℝ → ℝ}

theorem IsNoise.mean_translate (h : IsNoise v f) (a : ℝ) :
    (∫ z, z ∂(law f).map (· + a)) = a := by
  have := h.probability
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_id_of_secondMoment h.finitePower) (integrable_const a),
    h.mean_zero, integral_const, probReal_univ, one_smul, zero_add]

theorem IsNoise.secondMoment_translate (h : IsNoise v f) (a : ℝ) :
    (∫ z, (z - a) ^ 2 ∂(law f).map (· + a)) = v ^ 2 / 3 := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  simpa only [add_sub_cancel_right] using h.secondMoment

theorem IsNoise.variance_translate (h : IsNoise v f) (a : ℝ) :
    ProbabilityTheory.variance (fun z : ℝ => z) ((law f).map (· + a)) = v ^ 2 / 3 := by
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop), h.mean_translate,
    h.secondMoment_translate]

/-- Translation corollary of Theorem 1, with equality of laws at the specified
symmetry center. -/
theorem translated_comparison (hu : 0 < u) (hv : 0 < v)
    (h : IsNoise v f) (a : ℝ) :
    capacity u ((law f).map (· + a)) ≤ capacity u (uniformLaw v) ∧
    (capacity u ((law f).map (· + a)) = capacity u (uniformLaw v) ↔
      (law f).map (· + a) = (uniformLaw v).map (· + a)) := by
  have := h.probability
  have he : MeasurableEmbedding (· + a) := (MeasurableEquiv.addRight a).measurableEmbedding
  rw [capacity_translate, he.map_injective.eq_iff]
  exact capacity_theorem u v hu hv f h

/-- Density form of the corollary, using the half-open interval of width `2 * v`
centered at `a`. -/
theorem translated_density_comparison (hu : 0 < u) (hv : 0 < v)
    (h : IsNoise v f) (a : ℝ) :
    capacity u (law (fun z => f (z - a))) ≤ capacity u (uniformLaw v) ∧
    (capacity u (law (fun z => f (z - a))) = capacity u (uniformLaw v) ↔
      law (fun z => f (z - a)) =
        law (fun z => if a - v ≤ z ∧ z < a + v then 1 / (2 * v) else 0)) := by
  rw [law_translate, ← uniformLaw_translate]
  exact translated_comparison hu hv h a

/-- When the center is unspecified, the maximizing laws are precisely the
translates of the uniform law, at every positive power constraint. -/
theorem translated_maximizers (hu : 0 < u) (hv : 0 < v)
    {ν : Measure ℝ} (hν : ∃ (a : ℝ) (f : ℝ → ℝ), IsNoise v f ∧ ν = (law f).map (· + a)) :
    capacity u ν ≤ capacity u (uniformLaw v) ∧
    (capacity u ν = capacity u (uniformLaw v) ↔ ∃ b : ℝ, ν = (uniformLaw v).map (· + b)) := by
  obtain ⟨a, f, h, rfl⟩ := hν
  obtain ⟨hle, heq⟩ := translated_comparison hu hv h a
  refine ⟨hle, fun he => ⟨a, heq.mp he⟩, ?_⟩
  rintro ⟨b, hb⟩
  have := uniformLaw_probability hv
  rw [hb, capacity_translate]

end UnifBest
