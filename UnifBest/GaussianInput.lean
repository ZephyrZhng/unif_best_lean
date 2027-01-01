module

public import UnifBest.CapacityBounds

/-!
# Gaussian input and the high-power lower bound

Swap the two summands in the golden formula. The output divergence cancels
and the two joint divergences differ by the difference of entropies.
-/

public section

open MeasureTheory Real ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UnifBest

variable {u v w : ℝ} {f g : ℝ → ℝ} {s : ℝ≥0}

theorem outputLaw_comm (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    outputLaw μ ν = outputLaw ν μ := by
  unfold outputLaw Measure.snd jointLaw
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_map measurable_snd (by fun_prop),
    ← Measure.prod_swap (μ := μ) (ν := ν), Measure.map_map (by fun_prop) measurable_swap]
  congr 1
  funext p
  exact add_comm p.1 p.2

/-- The information difference for two independent symmetric log-concave
summands. Finiteness of all the KL divergences follows by testing against
a fixed unit-variance Gaussian. -/
theorem information_balance (hf : IsNoise v f) (hg : IsNoise w g) :
    (information (law g) (law f)).toReal + entropy f =
      (information (law f) (law g)).toReal + entropy g := by
  let := hf.probability
  let := hg.probability
  let q := gaussianPDFReal 0 1
  have hq : Measurable q := measurable_gaussianPDFReal _ _
  have hp : ∀ z, 0 < q z := fun z => gaussianPDFReal_pos _ _ _ one_ne_zero
  have hprob : IsProbabilityMeasure (law q) := by
    rw [show law q = gaussianReal 0 1 from gaussian_test_law one_pos]
    infer_instance
  have hi := (gaussian_test_expectation (Y := fun p : ℝ × ℝ => p.1 + p.2)
    (s := 1) one_pos (hf.output_secondMoment hg.finitePower).1).1
  have hi' := (gaussian_test_expectation (Y := fun p : ℝ × ℝ => p.1 + p.2)
    (s := 1) one_pos (hg.output_secondMoment hf.finitePower).1).1
  obtain ⟨ht, he⟩ := hf.klDiv_test hq hp hprob hi
  obtain ⟨ht', he'⟩ := hg.klDiv_test hq hp hprob hi'
  rw [golden_formula, ENNReal.add_lt_top] at ht ht'
  rw [golden_formula, ENNReal.toReal_add ht.1.ne ht.2.ne] at he
  rw [golden_formula, ENNReal.toReal_add ht'.1.ne ht'.2.ne, outputLaw_comm] at he'
  have hs : (∫ p : ℝ × ℝ, log (q (p.1 + p.2)) ∂(law f).prod (law g)) =
      ∫ p : ℝ × ℝ, log (q (p.1 + p.2)) ∂(law g).prod (law f) := by
    rw [← integral_prod_swap (μ := law g) (ν := law f)]
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm]
  rw [hs] at he'
  linarith only [he, he']

theorem gaussian_secondMoment (hs : 0 < s) :
    (∫ x : ℝ, x ^ 2 ∂law (gaussianPDFReal 0 s)) = (s : ℝ) := by
  rw [gaussian_test_law hs]
  have h := variance_fun_id_gaussianReal (μ := 0) (v := s)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [integral_id_gaussianReal, sub_zero] using h

theorem admissible_gaussian (hs : 0 < s) :
    Admissible (s : ℝ) (law (gaussianPDFReal 0 s)) := by
  refine ⟨?_, ?_, (gaussian_secondMoment hs).le⟩
  · rw [gaussian_test_law hs]
    infer_instance
  · rw [gaussian_test_law hs]
    exact (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq

/-- The same Gaussian can be used as the noise in the swapped channel. -/
theorem gaussian_isNoise (hs : 0 < s) :
    IsNoise (√(3 * (s : ℝ))) (gaussianPDFReal 0 s) := by
  have ha := admissible_gaussian hs
  refine ⟨measurable_gaussianPDFReal _ _, gaussianPDFReal_nonneg _ _, ha.probability, ?_, ?_,
    ha.finitePower, ?_⟩
  · intro z
    simp [gaussianPDFReal]
  · have hu : {z | 0 < gaussianPDFReal 0 s z} = Set.univ :=
      Set.eq_univ_of_forall fun x => gaussianPDFReal_pos _ _ _ hs.ne'
    rw [hu]
    have hsq := (convexOn_norm (E := ℝ) convex_univ).pow (fun _ _ => norm_nonneg _) 2
    refine ((concaveOn_const (-(log (2 * π * s) / 2)) convex_univ).sub
      (hsq.smul (show 0 ≤ (2 * (s : ℝ))⁻¹ by positivity))).congr ?_
    intro z _
    simp only [log_gaussian_test hs, Pi.sub_apply, smul_eq_mul, Pi.pow_apply, norm_eq_abs, sq_abs]
    rw [div_eq_inv_mul (z ^ 2)]
  · rw [gaussian_secondMoment hs, sq_sqrt (by positivity)]
    ring

theorem gaussian_entropy (hs : 0 < s) :
    entropy (gaussianPDFReal 0 s) = (1 / 2) * log (2 * π * exp 1 * s) := by
  have ha := admissible_gaussian hs
  let := ha.probability
  rw [entropy, (gaussian_isNoise hs).integral_mul,
    (gaussian_test_expectation (Y := fun x : ℝ => x) hs ha.finitePower).2,
    gaussian_secondMoment hs]
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  rw [show 2 * π * exp 1 * s = (2 * π * s) * exp 1 by ring,
    log_mul (by positivity) (exp_pos _).ne', log_exp]
  field_simp

theorem gaussian_information_lower (hs : 0 < s) (h : IsNoise v f) :
    (1 / 2) * log (2 * π * exp 1 * s) - entropy f ≤
      (information (law (gaussianPDFReal 0 s)) (law f)).toReal := by
  rw [← gaussian_entropy hs, sub_le_iff_le_add, information_balance h (gaussian_isNoise hs)]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- A Gaussian input of variance equal to the power budget gives the
lower bound used in (5). -/
theorem gaussian_lower (hu : 0 < u) (hv : 0 < v) (h : IsNoise v f) :
    (1 / 2) * log (2 * π * exp 1 * u) - entropy f ≤ (capacity u (law f)).toReal := by
  let s : ℝ≥0 := ⟨u, hu.le⟩
  have hs : 0 < s := NNReal.coe_pos.mp hu
  exact (gaussian_information_lower hs h).trans
    (ENNReal.toReal_mono (h.capacity_lt_top hu hv).ne
      (information_le_capacity (admissible_gaussian hs) (law f)))

end UnifBest
