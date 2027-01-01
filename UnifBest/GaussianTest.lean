module

public import UnifBest.Moments
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A Gaussian test density for the additive channel

The product law admits arbitrary input distributions with finite second
moment. Symmetry centers the noise, so the cross term vanishes independently
of the input mean.
-/

public section

open Real MeasureTheory ProbabilityTheory
open scoped NNReal

namespace UnifBest

variable {u v : ℝ} {μ ν : Measure ℝ} {f : ℝ → ℝ}

theorem integrable_id_of_secondMoment [IsFiniteMeasure μ]
    (hμ : Integrable (fun x : ℝ => x ^ 2) μ) : Integrable (fun x : ℝ => x) μ := by
  refine (hμ.add (integrable_const (1 : ℝ))).mono' (by fun_prop) ?_
  exact ae_of_all _ fun x => by
    simp only [norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- The mean vanishes by reflection about zero. -/
theorem IsNoise.mean_zero (h : IsNoise v f) : (∫ z : ℝ, z ∂law f) = 0 := by
  have hs := integral_neg_eq_self (fun z : ℝ => f z * z) volume
  simp only [← h.symmetric, mul_neg, integral_neg] at hs
  rw [← h.integral_mul]
  linarith only [hs]

/-- Second moments add with the usual cross term under the product law.
The formula does not assume that either law has a density. -/
theorem prod_secondMoment [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x ^ 2) μ) (hν : Integrable (fun z : ℝ => z ^ 2) ν) :
    Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (μ.prod ν) ∧
    (∫ p : ℝ × ℝ, (p.1 + p.2) ^ 2 ∂μ.prod ν) =
      (∫ x : ℝ, x ^ 2 ∂μ) + 2 * (∫ x : ℝ, x ∂μ) * (∫ z : ℝ, z ∂ν) + (∫ z : ℝ, z ^ 2 ∂ν) := by
  have h₁ := hμ.comp_fst ν
  have h₂ := hν.comp_snd μ
  have h₃ := ((integrable_id_of_secondMoment hμ).mul_prod
    (integrable_id_of_secondMoment hν)).const_mul (2 : ℝ)
  have hsum : (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) =
      fun p => (p.1 ^ 2 + 2 * (p.1 * p.2)) + p.2 ^ 2 := by
    funext p
    ring
  rw [hsum]
  refine ⟨(h₁.add h₃).add h₂, ?_⟩
  have h₄ : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 + 2 * (p.1 * p.2)) (μ.prod ν) := h₁.add h₃
  rw [integral_add h₄ h₂, integral_add h₁ h₃, integral_fun_fst (fun x : ℝ => x ^ 2),
    integral_fun_snd (fun x : ℝ => x ^ 2), integral_const_mul,
    integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
  simp [mul_assoc]

/-- The exact output power before applying the power constraint. -/
theorem IsNoise.output_secondMoment (h : IsNoise v f) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x ^ 2) μ) :
    Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (μ.prod (law f)) ∧
    (∫ p : ℝ × ℝ, (p.1 + p.2) ^ 2 ∂μ.prod (law f)) = (∫ x : ℝ, x ^ 2 ∂μ) + v ^ 2 / 3 := by
  let := h.probability
  simpa only [h.mean_zero, h.secondMoment, mul_zero, add_zero] using
    prod_secondMoment hμ h.finitePower

theorem gaussian_test_law {s : ℝ≥0} (hs : 0 < s) :
    law (gaussianPDFReal 0 s) = gaussianReal 0 s :=
  (gaussianReal_of_var_ne_zero 0 hs.ne').symm

theorem log_gaussian_test {s : ℝ≥0} (hs : 0 < s) (y : ℝ) :
    log (gaussianPDFReal 0 s y) =
      -(log (2 * π * s) / 2) - y ^ 2 / (2 * s) := by
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  rw [gaussianPDFReal, log_mul (by positivity) (exp_pos _).ne', log_inv,
    log_sqrt (by positivity), log_exp, sub_zero, neg_div, sub_eq_add_neg]

/-- Cross-entropy against a centered Gaussian of any positive variance.
The random variable `Y` is allowed to have an arbitrary distribution. -/
theorem gaussian_test_expectation {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {Y : Ω → ℝ} {s : ℝ≥0} (hs : 0 < s)
    (hi : Integrable (fun p => (Y p) ^ 2) ρ) :
    Integrable (fun p => log (gaussianPDFReal 0 s (Y p))) ρ ∧
    -(∫ p, log (gaussianPDFReal 0 s (Y p)) ∂ρ) =
      log (2 * π * s) / 2 + (∫ p, (Y p) ^ 2 ∂ρ) / (2 * s) := by
  simp only [log_gaussian_test hs]
  have hc := integrable_const (μ := ρ) (-(log (2 * π * s) / 2))
  have hp := hi.div_const (2 * (s : ℝ))
  refine ⟨hc.sub hp, ?_⟩
  rw [integral_sub hc hp, integral_div, integral_const]
  simp
  ring

/-- A probability density with positive values everywhere, and the
cross-entropy estimate for (3). The variance parameter is the upper bound
on the output second moment, including the full input power budget. -/
theorem exists_gaussian_test (hu : 0 < u) (hv : 0 < v) (ha : Admissible u μ) (h : IsNoise v f) :
    ∃ q : ℝ → ℝ, Measurable q ∧ (∀ x, 0 < q x) ∧ IsProbabilityMeasure (law q) ∧
      Integrable (fun p : ℝ × ℝ => log (q (p.1 + p.2))) (μ.prod (law f)) ∧
      -(∫ p : ℝ × ℝ, log (q (p.1 + p.2)) ∂μ.prod (law f)) ≤
        (1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) := by
  let := ha.probability
  let := h.probability
  have hs : 0 < u + v ^ 2 / 3 := add_pos hu (div_pos (pow_pos hv _) (by norm_num))
  let s : ℝ≥0 := ⟨u + v ^ 2 / 3, hs.le⟩
  have hs' : 0 < s := NNReal.coe_pos.mp hs
  obtain ⟨hi, he⟩ := h.output_secondMoment ha.finitePower
  obtain ⟨hq, hval⟩ := gaussian_test_expectation (Y := fun p : ℝ × ℝ => p.1 + p.2) hs' hi
  refine ⟨gaussianPDFReal 0 s, measurable_gaussianPDFReal _ _,
    fun y => gaussianPDFReal_pos _ _ y hs'.ne', ?_, hq, ?_⟩
  · rw [gaussian_test_law hs']
    infer_instance
  · rw [hval, he]
    have hbound : ((∫ x : ℝ, x ^ 2 ∂μ) + v ^ 2 / 3) / (2 * (s : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      change _ ≤ 1 / 2 * (2 * (u + v ^ 2 / 3))
      linarith only [ha.power]
    have hlog : 2 * π * exp 1 * (u + v ^ 2 / 3) = (2 * π * s) * exp 1 := by
      change _ = (2 * π * (u + v ^ 2 / 3)) * exp 1
      ring
    rw [hlog, log_mul (by positivity) (exp_pos _).ne', log_exp]
    linarith only [hbound]

end UnifBest
