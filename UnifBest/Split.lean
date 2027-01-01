module

public import UnifBest.Duality
public import UnifBest.GaussianTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gaussian reference and the loss decomposition

Equation (8) separates the noise entropy gap from the divergence of the
channel output relative to the chosen Gaussian. Both divergences are finite
before taking real parts. Taking the supremum over finite-power inputs
turns the output divergence into the infimum appearing in (10).
-/

@[expose] public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

noncomputable section

namespace UnifBest

/-- The centered Gaussian with variance `1 / (2*l)` for positive `l`. -/
def gaussianReference (l : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (1 / (2 * l)))

instance gaussianReference_probability (l : ℝ) : IsProbabilityMeasure (gaussianReference l) := by
  unfold gaussianReference
  infer_instance

/-- The Gaussian term `G` in (8). -/
def gaussianTerm (ρ : ℝ) : ℝ := ρ / 3 + (1 / 2) * log (π / (4 * ρ))

def outputLossValues (l : ℝ) (ν : Measure ℝ) : Set ℝ :=
  {d | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable (fun x => x ^ 2) μ ∧
    (klDiv (outputLaw μ ν) (gaussianReference l)).toReal = d}

/-- Output loss in (10), for noise laws with finite divergence at all
finite-power inputs. -/
def outputLoss (l : ℝ) (ν : Measure ℝ) : ℝ := sInf (outputLossValues l ν)

theorem outputLossValues_nonempty (l : ℝ) (ν : Measure ℝ) : (outputLossValues l ν).Nonempty :=
  ⟨_, Measure.dirac 0, inferInstance, (admissible_zero le_rfl).finitePower, rfl⟩

theorem outputLossValues_bddBelow (l : ℝ) (ν : Measure ℝ) : BddBelow (outputLossValues l ν) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨μ, _, _, rfl⟩
  exact ENNReal.toReal_nonneg

theorem le_outputLoss {l c : ℝ} {ν : Measure ℝ}
    (hc : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x => x ^ 2) μ →
      c ≤ (klDiv (outputLaw μ ν) (gaussianReference l)).toReal) :
    c ≤ outputLoss l ν := by
  apply le_csInf (outputLossValues_nonempty l ν)
  rintro _ ⟨μ, hp, hi, rfl⟩
  exact hc μ hp hi

theorem outputLoss_nonneg (l : ℝ) (ν : Measure ℝ) : 0 ≤ outputLoss l ν :=
  le_outputLoss fun _ _ _ => ENNReal.toReal_nonneg

theorem outputLoss_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (l : ℝ) (ν : Measure ℝ)
    (hi : Integrable (fun x => x ^ 2) μ) :
    outputLoss l ν ≤ (klDiv (outputLaw μ ν) (gaussianReference l)).toReal :=
  csInf_le (outputLossValues_bddBelow l ν) ⟨μ, inferInstance, hi, rfl⟩

variable {l v : ℝ} {f : ℝ → ℝ} {μ : Measure ℝ}

private theorem gaussianTerm_eq (hl : 0 < l) (hv : 0 < v) :
    gaussianTerm (l * v ^ 2) + log (2 * v) = l * (v ^ 2 / 3) + log (π / l) / 2 := by
  have he : π / l = (π / (4 * (l * v ^ 2))) * (2 * v) ^ 2 := by field_simp; ring
  rw [gaussianTerm, he, Real.log_mul (y := (2 * v) ^ 2) (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

namespace IsNoise

variable (h : IsNoise v f)
include h

/-- The Gaussian divergence of the joint law has a closed form, even
when the input is atomic. -/
theorem gaussian_joint_klDiv [IsProbabilityMeasure μ] (hl : 0 < l)
    (hμ : Integrable (fun x => x ^ 2) μ) :
    klDiv (jointLaw μ (law f)) (μ.prod (gaussianReference l)) < ⊤ ∧
    (klDiv (jointLaw μ (law f)) (μ.prod (gaussianReference l))).toReal =
      -entropy f + log (π / l) / 2 + l * ((∫ x, x ^ 2 ∂μ) + v ^ 2 / 3) := by
  let := h.probability
  let s := Real.toNNReal (1 / (2 * l))
  have hs : (s : ℝ) = 1 / (2 * l) := Real.coe_toNNReal _ (by positivity)
  have hs' : 0 < s := NNReal.coe_pos.mp (by rw [hs]; positivity)
  obtain ⟨hi, hpow⟩ := h.output_secondMoment hμ
  obtain ⟨hint, hval⟩ := gaussian_test_expectation
    (Y := fun p : ℝ × ℝ => p.1 + p.2) hs' hi
  have hp : IsProbabilityMeasure (law (gaussianPDFReal 0 s)) := by
    rw [gaussian_test_law hs']
    infer_instance
  have ht := h.klDiv_test (measurable_gaussianPDFReal _ _)
    (fun y => gaussianPDFReal_pos _ _ y hs'.ne') hp hint
  rw [gaussian_test_law hs'] at ht
  refine ⟨ht.1, ht.2.trans ?_⟩
  rw [sub_eq_add_neg, hval, hpow, hs, show 2 * π * (1 / (2 * l)) = π / l by field_simp]
  field_simp
  ring

theorem output_klDiv_lt_top [IsProbabilityMeasure μ] (hl : 0 < l)
    (hμ : Integrable (fun x => x ^ 2) μ) :
    klDiv (outputLaw μ (law f)) (gaussianReference l) < ⊤ := by
  let := h.probability
  have ht := (h.gaussian_joint_klDiv hl hμ).1
  rw [golden_formula, ENNReal.add_lt_top] at ht
  exact ht.2

/-- Equation (8). Information and the Gaussian output divergence are
finite by the same test of the joint law. -/
theorem information_split [IsProbabilityMeasure μ] (hl : 0 < l) (hv : 0 < v)
    (hμ : Integrable (fun x => x ^ 2) μ) :
    (information μ (law f)).toReal - l * (∫ x, x ^ 2 ∂μ) =
      gaussianTerm (l * v ^ 2) - (entropy f - log (2 * v)) -
        (klDiv (outputLaw μ (law f)) (gaussianReference l)).toReal := by
  let := h.probability
  obtain ⟨ht, he⟩ := h.gaussian_joint_klDiv hl hμ
  rw [golden_formula, ENNReal.add_lt_top] at ht
  rw [golden_formula, ENNReal.toReal_add ht.1.ne ht.2.ne] at he
  linarith only [he, gaussianTerm_eq hl hv]

/-- Supremizing (8) over the same finite-power inputs in both objectives
does not require an optimizing input or a limiting argument. -/
theorem penalizedCapacity_split (hl : 0 < l) (hv : 0 < v) :
    penalizedCapacity l (law f) =
      gaussianTerm (l * v ^ 2) - (entropy f - log (2 * v)) - outputLoss l (law f) := by
  refine le_antisymm (penalizedCapacity_le ?_) (sub_le_comm.mpr (le_outputLoss ?_))
  · intro μ hp hi
    rw [h.information_split hl hv hi]
    exact sub_le_sub_left (outputLoss_le l (law f) hi) _
  · intro μ hp hi
    rw [sub_le_comm, ← h.information_split hl hv hi]
    exact le_penalizedCapacity hi (h.penalizedValues_bddAbove hl)

end IsNoise

/-- In the uniform case the entropy gap vanishes. -/
theorem uniform_information_split [IsProbabilityMeasure μ] (hl : 0 < l) (hv : 0 < v)
    (hμ : Integrable (fun x => x ^ 2) μ) :
    (information μ (uniformLaw v)).toReal - l * (∫ x, x ^ 2 ∂μ) =
      gaussianTerm (l * v ^ 2) -
        (klDiv (outputLaw μ (uniformLaw v)) (gaussianReference l)).toReal := by
  have hu := uniformDensity_isNoise hv
  simpa only [hu.entropy_of_uniformLaw hv (law_uniformDensity v), law_uniformDensity,
    sub_self, sub_zero] using hu.information_split hl hv hμ

theorem uniform_output_klDiv_lt_top [IsProbabilityMeasure μ] (hl : 0 < l) (hv : 0 < v)
    (hμ : Integrable (fun x => x ^ 2) μ) :
    klDiv (outputLaw μ (uniformLaw v)) (gaussianReference l) < ⊤ := by
  rw [← law_uniformDensity]
  exact (uniformDensity_isNoise hv).output_klDiv_lt_top hl hμ

theorem uniform_penalizedCapacity_split (hl : 0 < l) (hv : 0 < v) :
    penalizedCapacity l (uniformLaw v) =
      gaussianTerm (l * v ^ 2) - outputLoss l (uniformLaw v) := by
  have hu := uniformDensity_isNoise hv
  simpa only [hu.entropy_of_uniformLaw hv (law_uniformDensity v), law_uniformDensity,
    sub_self, sub_zero] using hu.penalizedCapacity_split hl hv

/-- The strict comparison required in (10), expressed with the exact output
loss of the uniform channel before identifying it with the residue loss. -/
theorem IsNoise.penalizedCapacity_lt_uniform_iff (h : IsNoise v f) (hl : 0 < l) (hv : 0 < v) :
    penalizedCapacity l (law f) < penalizedCapacity l (uniformLaw v) ↔
      outputLoss l (uniformLaw v) < entropy f - log (2 * v) + outputLoss l (law f) := by
  rw [h.penalizedCapacity_split hl hv, uniform_penalizedCapacity_split hl hv,
    sub_sub, sub_lt_sub_iff_left]

end UnifBest
