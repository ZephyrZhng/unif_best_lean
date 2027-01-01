module

public import UnifBest.Golden
public import UnifBest.Regularity
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The test-density form of the golden formula

The input is an arbitrary probability measure. In coordinates (x,y) the
joint law has density f(y−x) with respect to input times Lebesgue measure.
Relative to input times a positive test density q the likelihood ratio is
therefore f(y−x)/q(y).
-/

public section

open MeasureTheory InformationTheory Real Filter
open scoped ENNReal

namespace UnifBest

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ} {f q : ℝ → ℝ}

theorem jointLaw_density (μ : Measure ℝ) [IsProbabilityMeasure μ] (hf : Measurable f) :
    jointLaw μ (law f) = (μ.prod volume).withDensity
      (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.2 - p.1))) := by
  have hm := measurePreserving_prod_add μ (volume : Measure ℝ)
  have hg : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.2 - p.1))) := by fun_prop
  rw [jointLaw, law, prod_withDensity_right hf.ennreal_ofReal]
  ext1 s hs
  rw [Measure.map_apply hm.measurable hs, withDensity_apply _ (hm.measurable hs),
    withDensity_apply _ hs, ← hm.setLIntegral_comp_preimage hs hg]
  simp only [add_sub_cancel_left]

theorem jointLaw_with_test (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hq : Measurable q) (hpos : ∀ z, 0 < q z) :
    jointLaw μ (law f) = (μ.prod (law q)).withDensity
      (fun p => ENNReal.ofReal (f (p.2 - p.1) / q p.2)) := by
  rw [jointLaw_density μ hf, law, prod_withDensity_right hq.ennreal_ofReal,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hpos _).le, mul_div_cancel₀ _ (hpos _).ne']

theorem llr_jointLaw_ae_of_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hnf : ∀ z, 0 ≤ f z)
    (hq : Measurable q) (hpos : ∀ z, 0 < q z) (hp : IsProbabilityMeasure (law q)) :
    (fun p : ℝ × ℝ => llr (jointLaw μ (law f)) (μ.prod (law q)) (p.1, p.1 + p.2))
      =ᵐ[μ.prod (law f)] fun p => log (f p.2) - log (q (p.1 + p.2)) := by
  let R (p : ℝ × ℝ) := ENNReal.ofReal (f (p.2 - p.1) / q p.2)
  have hm : Measurable R := by unfold R; fun_prop
  have ha : jointLaw μ (law f) ≪ μ.prod (law q) := by
    rw [jointLaw_with_test μ hf hq hpos]
    exact withDensity_absolutelyContinuous _ _
  have hr : (jointLaw μ (law f)).rnDeriv (μ.prod (law q)) =ᵐ[jointLaw μ (law f)] R := by
    apply ha.ae_eq
    rw [jointLaw_with_test μ hf hq hpos]
    exact Measure.rnDeriv_withDensity _ hm
  have hs : ∀ᵐ p ∂jointLaw μ (law f), R p ≠ 0 := by
    rw [jointLaw_with_test μ hf hq hpos, ae_withDensity_iff hm]
    exact Eventually.of_forall fun _ => id
  have H := ae_of_ae_map (μ := μ.prod (law f))
    (f := fun p => (p.1, p.1 + p.2)) (by fun_prop) (hr.and hs)
  filter_upwards [H] with p hp'
  rcases hp' with ⟨hr', hs'⟩
  simp only [R, add_sub_cancel_left, ENNReal.ofReal_ne_zero_iff, div_pos_iff_of_pos_right
    (hpos _)] at hr' hs'
  simp only [llr_def]
  rw [hr', ENNReal.toReal_ofReal (div_nonneg (hnf _) (hpos _).le),
    log_div hs'.ne' (hpos _).ne']

private theorem entropy_integral (hmf : Measurable f) (hnf : ∀ z, 0 ≤ f z)
    (he : Integrable (fun z => f z * log (f z))) :
    Integrable (fun z => log (f z)) (law f) ∧
    (∫ z, log (f z) ∂law f) = -entropy f := by
  rw [law, integrable_withDensity_iff_integrable_smul' hmf.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hmf.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hnf _), smul_eq_mul, entropy, neg_neg]
  exact ⟨he, trivial⟩

/-- The integrated test divergence is finite, with no density restriction on μ. -/
theorem klDiv_test_of_density (hmf : Measurable f) (hnf : ∀ z, 0 ≤ f z)
    (hprob : IsProbabilityMeasure (law f)) (hent : Integrable (fun z => f z * log (f z)))
    (hq : Measurable q) (hpos : ∀ z, 0 < q z)
    (hp : IsProbabilityMeasure (law q))
    (hi : Integrable (fun p : ℝ × ℝ => log (q (p.1 + p.2))) (μ.prod (law f))) :
    klDiv (jointLaw μ (law f)) (μ.prod (law q)) < ⊤ ∧
    (klDiv (jointLaw μ (law f)) (μ.prod (law q))).toReal =
      -entropy f - ∫ p : ℝ × ℝ, log (q (p.1 + p.2)) ∂μ.prod (law f) := by
  have ha : jointLaw μ (law f) ≪ μ.prod (law q) := by
    rw [jointLaw_with_test μ hmf hq hpos]
    exact withDensity_absolutelyContinuous _ _
  have hl := llr_jointLaw_ae_of_density μ hmf hnf hq hpos hp
  obtain ⟨hf, he⟩ := entropy_integral hmf hnf hent
  have hm : AEMeasurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) (μ.prod (law f)) := by fun_prop
  have hmeas := (measurable_llr (jointLaw μ (law f)) (μ.prod (law q))).aestronglyMeasurable
    (μ := jointLaw μ (law f))
  have hint := (integrable_map_measure hmeas hm).mpr (((hf.comp_snd μ).sub hi).congr hl.symm)
  refine ⟨lt_top_iff_ne_top.mpr (klDiv_ne_top ha hint), ?_⟩
  rw [toReal_klDiv_of_measure_eq ha (by simp)]
  refine (integral_map hm hmeas).trans ?_
  rw [integral_congr_ae hl,
    integral_sub (hf.comp_snd μ) hi, integral_fun_snd (fun z => log (f z)),
    probReal_univ, one_smul, he]

namespace BoundedNoise

variable (h : BoundedNoise f)
include h

theorem llr_jointLaw_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hq : Measurable q) (hpos : ∀ z, 0 < q z) (hp : IsProbabilityMeasure (law q)) :
    (fun p : ℝ × ℝ => llr (jointLaw μ (law f)) (μ.prod (law q)) (p.1, p.1 + p.2))
      =ᵐ[μ.prod (law f)] fun p => log (f p.2) - log (q (p.1 + p.2)) :=
  llr_jointLaw_ae_of_density μ h.measurable h.nonneg hq hpos hp

theorem klDiv_test (hq : Measurable q) (hpos : ∀ z, 0 < q z)
    (hp : IsProbabilityMeasure (law q))
    (hi : Integrable (fun p : ℝ × ℝ => log (q (p.1 + p.2))) (μ.prod (law f))) :
    klDiv (jointLaw μ (law f)) (μ.prod (law q)) < ⊤ ∧
    (klDiv (jointLaw μ (law f)) (μ.prod (law q))).toReal =
      -entropy f - ∫ p : ℝ × ℝ, log (q (p.1 + p.2)) ∂μ.prod (law f) :=
  klDiv_test_of_density h.measurable h.nonneg h.probability h.integrable_entropy hq hpos hp hi

theorem information_le_test (hq : Measurable q) (hpos : ∀ z, 0 < q z)
    (hp : IsProbabilityMeasure (law q))
    (hi : Integrable (fun p : ℝ × ℝ => log (q (p.1 + p.2))) (μ.prod (law f))) :
    (information μ (law f)).toReal ≤
      -entropy f - ∫ p : ℝ × ℝ, log (q (p.1 + p.2)) ∂μ.prod (law f) := by
  let := h.probability
  obtain ⟨ht, he⟩ := h.klDiv_test hq hpos hp hi
  exact (ENNReal.toReal_mono ht.ne (information_le_klDiv μ (law f) (law q))).trans_eq he

end BoundedNoise

namespace IsNoise

variable (h : IsNoise v f)
include h

theorem llr_jointLaw_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hq : Measurable q) (hpos : ∀ z, 0 < q z) (hp : IsProbabilityMeasure (law q)) :
    (fun p : ℝ × ℝ => llr (jointLaw μ (law f)) (μ.prod (law q)) (p.1, p.1 + p.2))
      =ᵐ[μ.prod (law f)] fun p => log (f p.2) - log (q (p.1 + p.2)) :=
  h.boundedNoise.llr_jointLaw_ae μ hq hpos hp

theorem klDiv_test (hq : Measurable q) (hpos : ∀ z, 0 < q z)
    (hp : IsProbabilityMeasure (law q))
    (hi : Integrable (fun p : ℝ × ℝ => log (q (p.1 + p.2))) (μ.prod (law f))) :
    klDiv (jointLaw μ (law f)) (μ.prod (law q)) < ⊤ ∧
    (klDiv (jointLaw μ (law f)) (μ.prod (law q))).toReal =
      -entropy f - ∫ p : ℝ × ℝ, log (q (p.1 + p.2)) ∂μ.prod (law f) :=
  h.boundedNoise.klDiv_test hq hpos hp hi

theorem information_le_test (hq : Measurable q) (hpos : ∀ z, 0 < q z)
    (hp : IsProbabilityMeasure (law q))
    (hi : Integrable (fun p : ℝ × ℝ => log (q (p.1 + p.2))) (μ.prod (law f))) :
    (information μ (law f)).toReal ≤
      -entropy f - ∫ p : ℝ × ℝ, log (q (p.1 + p.2)) ∂μ.prod (law f) :=
  h.boundedNoise.information_le_test hq hpos hp hi

end IsNoise

end UnifBest
