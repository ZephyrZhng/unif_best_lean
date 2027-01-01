module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An exponential tilt estimate for (39)

Hoeffding's lemma bounds the cost of a potential in an interval of width
`M`. A second potential costs at most its mean under the tilted law.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter

namespace UnifBest

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {B H : ℝ → ℝ} {M C U : ℝ}

/-- Hoeffding's lemma at unit parameter, without centering in the conclusion. -/
theorem tilt_cost_zero (hmB : AEMeasurable B μ) (hB : ∀ᵐ x ∂μ, B x ∈ Icc 0 M) :
    0 < (∫ x, exp (B x) ∂μ) ∧ log (∫ x, exp (B x) ∂μ) ≤ (∫ x, B x ∂μ) + M ^ 2 / 8 := by
  have hi : Integrable (fun x => exp (B x)) μ := by
    simpa using integrable_exp_mul_of_mem_Icc (t := 1) hmB hB
  have hpos := integral_exp_pos hi
  refine ⟨hpos, (log_le_iff_le_exp hpos).mpr ?_⟩
  have h := (hasSubgaussianMGF_of_mem_Icc hmB hB).mgf_le 1
  simp only [mgf, one_mul, sub_zero, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat,
    norm_eq_abs, div_pow, sq_abs, one_pow, mul_one] at h
  rw [exp_add]
  have hM : M ^ 2 / 2 ^ 2 / 2 = M ^ 2 / 8 := by ring
  rw [hM] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  rw [← integral_const_mul]
  exact le_of_eq (integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [← exp_add, add_comm, sub_add_cancel]))

omit [IsProbabilityMeasure μ] in
/-- An upper bound on the tilted expectation controls the change in the
normalizing integral. This step does not require a bounded perturbation. -/
theorem exp_tilt_le
    (hiB : Integrable (fun x => exp (B x)) μ)
    (hi : Integrable (fun x => exp (B x + H x)) μ)
    (hiH : Integrable (fun x => exp (B x + H x) * H x) μ)
    (hU : (∫ x, exp (B x + H x) * H x ∂μ) ≤ (∫ x, exp (B x + H x) ∂μ) * U) :
    (∫ x, exp (B x + H x) ∂μ) ≤ exp U * (∫ x, exp (B x) ∂μ) := by
  have hp (x : ℝ) :
      exp (B x + H x) * (U + 1) - exp (B x + H x) * H x ≤ exp U * exp (B x) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (U - H x)) (exp_pos (B x + H x)).le
    rw [← exp_add, show B x + H x + (U - H x) = U + B x by ring, exp_add U] at h
    linarith only [h]
  have h := integral_mono ((hi.mul_const (U + 1)).sub hiH) (hiB.const_mul (exp U)) hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hi.mul_const _) hiH, integral_mul_const, integral_const_mul] at h
  linarith only [h, hU]

theorem tilt_cost_of_integrable
    (hmB : AEMeasurable B μ) (hB : ∀ᵐ x ∂μ, B x ∈ Icc 0 M)
    (hi : Integrable (fun x => exp (B x + H x)) μ)
    (hiH : Integrable (fun x => exp (B x + H x) * H x) μ)
    (hU : (∫ x, exp (B x + H x) * H x ∂μ) ≤ (∫ x, exp (B x + H x) ∂μ) * U) :
    0 < (∫ x, exp (B x + H x) ∂μ) ∧
      log (∫ x, exp (B x + H x) ∂μ) ≤ (∫ x, B x ∂μ) + M ^ 2 / 8 + U := by
  have hiB : Integrable (fun x => exp (B x)) μ := by
    simpa using integrable_exp_mul_of_mem_Icc (t := 1) hmB hB
  have hp := integral_exp_pos hi
  refine ⟨hp, (log_le_iff_le_exp hp).mpr ?_⟩
  obtain ⟨hpB, hlB⟩ := tilt_cost_zero hmB hB
  rw [add_comm _ U, exp_add]
  exact (exp_tilt_le hiB hi hiH hU).trans
    (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hpB).mp hlB) (exp_pos _).le)

theorem tilt_integrable
    (hmB : AEMeasurable B μ) (hmH : AEMeasurable H μ)
    (hB : ∀ᵐ x ∂μ, B x ∈ Icc 0 M) (hH : ∀ᵐ x ∂μ, |H x| ≤ C) :
    Integrable (fun x => exp (B x + H x)) μ ∧
      Integrable (fun x => exp (B x + H x) * H x) μ := by
  have hb : ∀ᵐ x ∂μ, B x + H x ∈ Icc (-C) (M + C) := by
    filter_upwards [hB, hH] with x hx hy
    rw [abs_le] at hy
    exact ⟨le_add_of_nonneg_of_le hx.1 hy.1, add_le_add hx.2 hy.2⟩
  have hi : Integrable (fun x => exp (B x + H x)) μ := by
    simpa using integrable_exp_mul_of_mem_Icc (t := 1) (hmB.add hmH) hb
  have hiH : Integrable (fun x => exp (B x + H x) * H x) μ := by
    simp_rw [mul_comm _ (H _)]
    exact hi.bdd_mul hmH.aestronglyMeasurable (by simpa only [norm_eq_abs] using hH)
  exact ⟨hi, hiH⟩

/-- Log-normalizer bound for (39). Integrability follows from the almost
everywhere bounds on the two potentials. -/
theorem tilt_cost
    (hmB : AEMeasurable B μ) (hmH : AEMeasurable H μ)
    (hB : ∀ᵐ x ∂μ, B x ∈ Icc 0 M) (hH : ∀ᵐ x ∂μ, |H x| ≤ C)
    (hU : (∫ x, exp (B x + H x) * H x ∂μ) ≤ (∫ x, exp (B x + H x) ∂μ) * U) :
    0 < (∫ x, exp (B x + H x) ∂μ) ∧
      log (∫ x, exp (B x + H x) ∂μ) ≤ (∫ x, B x ∂μ) + M ^ 2 / 8 + U := by
  obtain ⟨hi, hiH⟩ := tilt_integrable hmB hmH hB hH
  exact tilt_cost_of_integrable hmB hB hi hiH hU

end UnifBest
