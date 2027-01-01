module

public import UnifBest.EntropyContinuity
public import UnifBest.Duality
public import UnifBest.GaussianTest
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod

/-!
# Channel output densities and entropy

Convolution with an arbitrary input law preserves the density bound
and contracts the integral of the absolute difference. The likelihood
ratio formula for mutual information then gives the difference of the
two differential entropies for every finite-power input.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal

namespace UnifBest

/-- Output density of an additive channel driven by an arbitrary input law. -/
@[expose] noncomputable def outputDensity (μ : Measure ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x, f (y - x) ∂μ

variable {v M : ℝ} {f g : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

namespace IsNoise

variable (h : IsNoise v f)
include h

theorem measurable_outputDensity (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (outputDensity μ f) := by
  have hm : Measurable (fun p : ℝ × ℝ => f (p.2 - p.1)) :=
    h.measurable.comp (measurable_snd.sub measurable_fst)
  exact hm.stronglyMeasurable.integral_prod_left' (μ := μ) |>.measurable

theorem output_fiber_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    Integrable (fun x => f (y - x)) μ := by
  have hm : Measurable (fun x => f (y - x)) := h.measurable.comp (measurable_const.sub measurable_id')
  refine Integrable.of_bound hm.aestronglyMeasurable (f 0) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (h.nonneg _)]
  exact h.le_zero _

theorem outputLaw_density (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    outputLaw μ (law f) = law (outputDensity μ f) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.2 - p.1))) :=
    (h.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal
  ext1 s hs
  rw [outputLaw, jointLaw_density μ h.measurable, Measure.snd_apply hs,
    withDensity_apply _ (measurable_snd hs), ← univ_prod, setLIntegral_prod_symm _ hm.aemeasurable,
    law, withDensity_apply _ hs]
  apply lintegral_congr
  intro y
  rw [Measure.restrict_univ, outputDensity, ofReal_integral_eq_lintegral_ofReal
    (h.output_fiber_integrable μ y) (ae_of_all _ fun _ => h.nonneg _)]

theorem outputDensity_secondMoment (hμ : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun y : ℝ => y ^ 2) (law (outputDensity μ f)) ∧
      (∫ y, y ^ 2 ∂law (outputDensity μ f)) = (∫ x, x ^ 2 ∂μ) + v ^ 2 / 3 := by
  have := h.probability
  rw [← h.outputLaw_density μ, outputLaw, Measure.snd, jointLaw,
    Measure.map_map measurable_snd (by fun_prop), integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  exact h.output_secondMoment hμ

theorem outputDensity_bounds (hv : 0 < v) (hμ : Integrable (fun x => x ^ 2) μ) :
    EntropyBounds (√6 / (2 * v)) (outputDensity μ f) := by
  have := h.probability
  refine ⟨h.measurable_outputDensity μ, fun _ => integral_nonneg (fun _ => h.nonneg _),
    ?_, ?_, (h.outputDensity_secondMoment hμ).1⟩
  · intro y
    exact (integral_mono (h.output_fiber_integrable μ y) (integrable_const (√6 / (2 * v)))
      (fun x => h.density_bound hv (y - x))).trans_eq (by simp)
  · rw [← h.outputLaw_density μ]
    infer_instance

/-- Convolution by a probability measure contracts the L¹ distance. -/
theorem outputDensity_contraction (hg : IsNoise v g) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ y, |outputDensity μ f y - outputDensity μ g y|) ≤ ∫ z, |f z - g z| := by
  let D := fun z => |f z - g z|
  have hi : Integrable D := (h.integrable.sub hg.integrable).abs
  have hp : Integrable (fun p : ℝ × ℝ => D (p.2 - p.1)) (μ.prod volume) :=
    (measurePreserving_prod_sub μ volume).integrable_comp_of_integrable (hi.comp_snd μ)
  calc
    _ ≤ ∫ y, ∫ x, D (y - x) ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hp.integral_prod_right
      filter_upwards with y
      dsimp only [outputDensity]
      rw [← integral_sub (h.output_fiber_integrable μ y) (hg.output_fiber_integrable μ y)]
      exact abs_integral_le_integral_abs
    _ = ∫ p, D (p.2 - p.1) ∂μ.prod volume := (integral_prod_symm _ hp).symm
    _ = ∫ z, D z := by
      rw [integral_prod _ hp]
      simp only [integral_sub_right_eq_self, integral_const, probReal_univ, one_smul]

omit h in
private theorem llr_common_density {α : Type*} [MeasurableSpace α]
    {P Q ξ : Measure α} [SigmaFinite P] [SigmaFinite Q] [SigmaFinite ξ]
    (hac : P ≪ Q) {F G : α → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hp : P = ξ.withDensity (fun x => ENNReal.ofReal (F x)))
    (hq : Q = ξ.withDensity (fun x => ENNReal.ofReal (G x))) :
    llr P Q =ᵐ[P] fun x => log (F x) - log (G x) := by
  have hP : P ≪ ξ := by rw [hp]; exact withDensity_absolutelyContinuous _ _
  have hQ : Q ≪ ξ := by rw [hq]; exact withDensity_absolutelyContinuous _ _
  have h₁ : P.rnDeriv ξ =ᵐ[ξ] fun x => ENNReal.ofReal (F x) := by
    rw [hp]
    exact Measure.rnDeriv_withDensity ξ hF.ennreal_ofReal
  have h₂ : Q.rnDeriv ξ =ᵐ[ξ] fun x => ENNReal.ofReal (G x) := by
    rw [hq]
    exact Measure.rnDeriv_withDensity ξ hG.ennreal_ofReal
  filter_upwards [hac.ae_eq (Measure.rnDeriv_eq_div hP hQ), hP.ae_eq h₁, hP.ae_eq h₂,
    Measure.rnDeriv_pos hP, (Measure.rnDeriv_pos hQ).filter_mono hac.ae_le] with x hx hx₁ hx₂ hx₃ hx₄
  rw [hx₁, ENNReal.ofReal_pos] at hx₃
  rw [hx₂, ENNReal.ofReal_pos] at hx₄
  simp only [llr_def, hx, hx₁, hx₂, ENNReal.toReal_div, ENNReal.toReal_ofReal hx₃.le,
    ENNReal.toReal_ofReal hx₄.le, log_div hx₃.ne' hx₄.ne']

/-- Entropy difference formula for any input with finite second moment.
The output density may vanish on sets of positive Lebesgue measure. -/
theorem information_eq_entropy_sub (hv : 0 < v) (hμ : Integrable (fun x => x ^ 2) μ) :
    (information μ (law f)).toReal = entropy (outputDensity μ f) - entropy f := by
  have := h.probability
  let P := jointLaw μ (law f)
  let Q := μ.prod (outputLaw μ (law f))
  let q := outputDensity μ f
  have hq := h.outputDensity_bounds hv hμ
  have hq' : Measurable q := hq.measurable
  have hac : P ≪ Q := (klDiv_ne_top_iff.mp
    (h.information_penalized_gaussian one_pos hμ).1.ne).1
  have he : Q = (μ.prod volume).withDensity (fun p => ENNReal.ofReal (q p.2)) := by
    unfold Q
    rw [h.outputLaw_density μ, law, prod_withDensity_right hq'.ennreal_ofReal]
  have hllr : llr P Q =ᵐ[P] fun p => log (f (p.2 - p.1)) - log (q p.2) :=
    llr_common_density hac (h.measurable.comp (measurable_snd.sub measurable_fst))
      (hq'.comp measurable_snd) (jointLaw_density μ h.measurable) he
  let T := fun p : ℝ × ℝ => (p.1, p.1 + p.2)
  have hT : Measurable T := by unfold T; fun_prop
  have hf : Integrable (fun z => log (f z)) (law f) :=
    h.integrable_mul_iff.mp h.integrable_entropy
  have hm : Measurable (fun p : ℝ × ℝ => log (f (p.2 - p.1))) :=
    h.measurable.log.comp (measurable_snd.sub measurable_fst)
  have hf' : Integrable (fun p : ℝ × ℝ => log (f (p.2 - p.1))) P := by
    rw [show P = (μ.prod (law f)).map T from rfl,
      integrable_map_measure hm.aestronglyMeasurable hT.aemeasurable]
    simpa only [T, Function.comp_def, add_sub_cancel_left] using hf.comp_snd μ
  have hout : law q = P.map Prod.snd := (h.outputLaw_density μ).symm
  have hiq : Integrable (fun y => log (q y)) (law q) :=
    hq.integrable_mul_iff.mp hq.integrable_entropy
  rw [hout, integrable_map_measure hq'.log.aestronglyMeasurable
    measurable_snd.aemeasurable] at hiq
  have hiq' : Integrable (fun p : ℝ × ℝ => log (q p.2)) P := hiq
  have hleft : (∫ p, log (f (p.2 - p.1)) ∂P) = -entropy f := by
    rw [show P = (μ.prod (law f)).map T from rfl, integral_map hT.aemeasurable
      hm.aestronglyMeasurable]
    simp only [T, add_sub_cancel_left]
    rw [integral_fun_snd (fun z => log (f z)), probReal_univ, one_smul, entropy, neg_neg,
      h.integral_mul (fun z => log (f z))]
  have hright : (∫ p, log (q p.2) ∂P) = -entropy q := by
    rw [entropy, neg_neg, hq.integral_mul (fun y => log (q y))]
    change _ = ∫ y, log (q y) ∂law q
    rw [hout, integral_map measurable_snd.aemeasurable hq'.log.aestronglyMeasurable]
  change (klDiv P Q).toReal = entropy q - entropy f
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
    integral_sub hf' hiq', hleft, hright]
  ring

end IsNoise
end UnifBest
