module

public import UnifBest.Duality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convexity in the channel law for Lemma 4

Keep the component of a mixture as a tag on both measures in relative
entropy. The tagged divergence is the sum of the component divergences.
Forgetting the tag gives joint convexity by data processing. For a fixed
input both measures defining mutual information depend linearly on the
noise law, and the power penalty is independent of that law.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace UnifBest

section Divergence

variable {α : Type*} [MeasurableSpace α]

private theorem density_map {β : Type*} [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) (ν : Measure α) :
    (ν.map f).withDensity g = (ν.withDensity (g ∘ f)).map f := by
  ext1 s hs
  rw [withDensity_apply _ hs, Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    setLIntegral_map hs hg hf]
  rfl

private theorem forget_tag (μ ν : Measure α) :
    ((μ.map Sum.inl + ν.map Sum.inr : Measure (α ⊕ α)).map (Sum.elim id id)) = μ + ν := by
  have hm : Measurable (Sum.elim id id : α ⊕ α → α) := measurable_id.sumElim measurable_id
  rw [Measure.map_add _ _ hm, Measure.map_map hm measurable_inl,
    Measure.map_map hm measurable_inr]
  change μ.map id + ν.map id = μ + ν
  rw [Measure.map_id, Measure.map_id]

/-- Relative entropy is subadditive under simultaneous addition of
finite measures, also when one component divergence is infinite. -/
theorem klDiv_add_le (μ ν ρ σ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] :
    klDiv (μ + ρ) (ν + σ) ≤ klDiv μ ν + klDiv ρ σ := by
  by_cases hμ : μ ≪ ν
  swap
  · simp [klDiv_of_not_ac hμ]
  by_cases hρ : ρ ≪ σ
  swap
  · simp [klDiv_of_not_ac hρ]
  let P : Measure (α ⊕ α) := μ.map Sum.inl + ρ.map Sum.inr
  let Q : Measure (α ⊕ α) := ν.map Sum.inl + σ.map Sum.inr
  let g := Sum.elim (μ.rnDeriv ν) (ρ.rnDeriv σ)
  have hg : Measurable g :=
    (Measure.measurable_rnDeriv μ ν).sumElim (Measure.measurable_rnDeriv ρ σ)
  have hd : Q.withDensity g = P := by
    unfold Q P
    rw [withDensity_add_measure, density_map measurable_inl hg, density_map measurable_inr hg]
    change (ν.withDensity (μ.rnDeriv ν)).map Sum.inl +
      (σ.withDensity (ρ.rnDeriv σ)).map Sum.inr = _
    rw [Measure.withDensity_rnDeriv_eq _ _ hμ, Measure.withDensity_rnDeriv_eq _ _ hρ]
  have hac : P ≪ Q := hd ▸ withDensity_absolutelyContinuous Q g
  have hr : P.rnDeriv Q =ᵐ[Q] g := by
    rw [← hd]
    exact Measure.rnDeriv_withDensity Q hg
  have he : klDiv P Q = klDiv μ ν + klDiv ρ σ := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac, klDiv_eq_lintegral_klFun_of_ac hμ,
      klDiv_eq_lintegral_klFun_of_ac hρ]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (klFun (g x).toReal) ∂Q := by
        apply lintegral_congr_ae
        filter_upwards [hr] with x hx
        rw [hx]
      _ = _ := by
        have hm : Measurable (fun x => ENNReal.ofReal (klFun (g x).toReal)) := by fun_prop
        unfold Q
        rw [lintegral_add_measure, lintegral_map hm measurable_inl,
          lintegral_map hm measurable_inr]
        rfl
  have h := klDiv_map_le P Q (measurable_id.sumElim measurable_id :
    Measurable (Sum.elim id id : α ⊕ α → α))
  rw [he] at h
  unfold P Q at h
  rwa [forget_tag, forget_tag] at h

end Divergence

/-- Forgetting the mixture component can only decrease the mutual
information bound at a fixed input. No density is needed for this step. -/
theorem information_mixture_le (μ ν τ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] (a b : ℝ≥0) :
    information μ (a • ν + b • τ) ≤
      (a : ℝ≥0∞) * information μ ν + (b : ℝ≥0∞) * information μ τ := by
  have hj : jointLaw μ (a • ν + b • τ) = a • jointLaw μ ν + b • jointLaw μ τ := by
    unfold jointLaw
    have hm : Measurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) := by fun_prop
    rw [Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
      Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable]
  have ho : outputLaw μ (a • ν + b • τ) = a • outputLaw μ ν + b • outputLaw μ τ := by
    unfold outputLaw Measure.snd
    rw [hj, Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable]
  change klDiv (jointLaw μ (a • ν + b • τ)) (μ.prod (outputLaw μ (a • ν + b • τ))) ≤ _
  rw [hj, ho, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right]
  refine (klDiv_add_le _ _ _ _).trans ?_
  rw [klDiv_smul_same, klDiv_smul_same]
  exact le_rfl

variable {v l a b : ℝ} {f g h : ℝ → ℝ}

/-- Densities need coincide with their mixture only almost everywhere. -/
theorem law_mixture (hf : IsNoise v f) (hg : IsNoise v g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmix : ∀ᵐ z ∂volume, h z = a * f z + b * g z) :
    law h = NNReal.mk a ha • law f + NNReal.mk b hb • law g := by
  let A := ENNReal.ofReal a
  let B := ENNReal.ofReal b
  have he : (fun z => ENNReal.ofReal (h z)) =ᵐ[volume]
      A • (fun z => ENNReal.ofReal (f z)) + B • (fun z => ENNReal.ofReal (g z)) := by
    filter_upwards [hmix] with z hz
    rw [hz, ENNReal.ofReal_add (mul_nonneg ha (hf.nonneg _)) (mul_nonneg hb (hg.nonneg _)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    rfl
  unfold law
  rw [withDensity_congr_ae he, withDensity_add_left
    (hf.measurable.ennreal_ofReal.const_smul A), withDensity_smul A hf.measurable.ennreal_ofReal,
    withDensity_smul B hg.measurable.ennreal_ofReal, ENNReal.smul_def, ENNReal.smul_def]
  unfold A B
  rw [ENNReal.ofReal_eq_coe_nnreal ha, ENNReal.ofReal_eq_coe_nnreal hb]

/-- Convexity of mutual information in the density of the additive noise.
The weighted law is represented by `h`. -/
theorem information_convex {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun x : ℝ => x ^ 2) μ)
    (hf : IsNoise v f) (hg : IsNoise v g) (hh : IsNoise v h)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmix : ∀ᵐ z ∂volume, h z = a * f z + b * g z) :
    (information μ (law h)).toReal ≤
      a * (information μ (law f)).toReal + b * (information μ (law g)).toReal := by
  have := hf.probability
  have := hg.probability
  have hle := information_mixture_le μ (law f) (law g) (NNReal.mk a ha) (NNReal.mk b hb)
  rw [← law_mixture hf hg ha hb hmix] at hle
  have h₁ := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := NNReal.mk a ha))
    (hf.information_penalized_gaussian one_pos hi).1.ne
  have h₂ := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := NNReal.mk b hb))
    (hg.information_penalized_gaussian one_pos hi).1.ne
  have h₃ := (hh.information_penalized_gaussian one_pos hi).1.ne
  have hreal := (ENNReal.toReal_le_toReal h₃ (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)).mpr hle
  simpa only [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mk]
    using hreal

/-- The supremum over the common set of finite-power inputs preserves
convexity along any mixture that lies in the fixed-variance class. -/
theorem penalizedCapacity_convex (hl : 0 < l)
    (hf : IsNoise v f) (hg : IsNoise v g) (hh : IsNoise v h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hmix : ∀ᵐ z ∂volume, h z = a * f z + b * g z) :
    penalizedCapacity l (law h) ≤
      a * penalizedCapacity l (law f) + b * penalizedCapacity l (law g) := by
  apply penalizedCapacity_le
  intro μ hμ hi
  have h₁ := le_penalizedCapacity hi (hf.penalizedValues_bddAbove hl)
  have h₂ := le_penalizedCapacity hi (hg.penalizedValues_bddAbove hl)
  have h₃ := information_convex hi hf hg hh ha hb hmix
  have he := congrArg (fun t => t * (l * ∫ x, x ^ 2 ∂μ)) hab
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb, he]

end UnifBest
