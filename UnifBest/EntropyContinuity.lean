module

public import UnifBest.NoiseDistance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Uniform control of entropy under changes of density

For densities bounded by `M`, compare their entropy integrands using
a positive Gaussian of height `exp (-A)` and exponent `-b x²`.
The estimate separates the integral of their absolute difference,
a multiple of the second moments, and the mass of this Gaussian.
-/

public section

open MeasureTheory Real

namespace UnifBest

/-- The same bounds will apply to a noise density and its convolution
with a finite-power input. -/
structure EntropyBounds (M : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bound : ∀ x, f x ≤ M
  probability : IsProbabilityMeasure (law f)
  finitePower : Integrable (fun x : ℝ => x ^ 2) (law f)

variable {M A b v : ℝ} {f g : ℝ → ℝ}

theorem IsNoise.entropyBounds (h : IsNoise v f) (hv : 0 < v) :
    EntropyBounds (√6 / (2 * v)) f :=
  ⟨h.measurable, h.nonneg, h.density_bound hv, h.probability, h.finitePower⟩

private theorem entropy_integrand_order {x y u : ℝ}
    (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ M) (hu : 0 ≤ u) :
    |x * log x - y * log y| ≤ (M + u) * (x - y) + exp (-u) := by
  have hx₀ := hy.trans hxy
  rcases hx₀.eq_or_lt with h | h
  · have hy' := hy.antisymm (hxy.trans_eq h.symm)
    simp [← h, ← hy', (exp_pos _).le]
  have h₁ : y * log y ≤ y * log x := by
    rcases hy.eq_or_lt with h' | h'
    · simp [← h']
    exact mul_le_mul_of_nonneg_left (log_le_log h' hxy) hy
  have h₂ : y * log x - y * log y ≤ x - y := by
    rcases hy.eq_or_lt with h' | h'
    · simpa [← h'] using h.le
    have hlog := log_le_sub_one_of_pos (div_pos h h')
    rw [log_div h.ne' h'.ne'] at hlog
    have hm := mul_le_mul_of_nonneg_right hlog hy
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ h'.ne'] at hm
    linarith only [hm]
  have hd := sub_nonneg.mpr hxy
  have h₃ : (x - y) * (-u - log x) ≤ exp (-u) := by
    have he := log_le_sub_one_of_pos (div_pos (exp_pos (-u)) h)
    rw [log_div (exp_pos _).ne' h.ne', log_exp] at he
    calc
      _ ≤ (x - y) * (exp (-u) / x) :=
        mul_le_mul_of_nonneg_left (by linarith only [he]) hd
      _ ≤ x * (exp (-u) / x) :=
        mul_le_mul_of_nonneg_right (sub_le_self x hy) (by positivity)
      _ = _ := mul_div_cancel₀ _ h.ne'
  apply abs_le.mpr
  constructor
  · linarith only [h₁, h₃, mul_nonneg (hx₀.trans hx) hd]
  · have h₄ : log x + 1 ≤ M := by linarith only [log_le_sub_one_of_pos h, hx]
    linarith only [h₂, mul_le_mul_of_nonneg_left h₄ hd, mul_nonneg hu hd, exp_pos (-u)]

private theorem entropy_integrand_bound {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ M) (hy' : y ≤ M)
    (hA : 0 ≤ A) (hb : 0 < b) (z : ℝ) :
    |x * log x - y * log y| ≤
      (M + A) * |x - y| + b * (x * z ^ 2 + y * z ^ 2) + exp (-A) * exp (-b * z ^ 2) := by
  have hu : 0 ≤ A + b * z ^ 2 := by positivity
  rw [← exp_add, show -A + -b * z ^ 2 = -(A + b * z ^ 2) by ring]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [entropy_integrand_order hy h hx' hu, mul_nonneg (mul_nonneg hb.le hy) (sq_nonneg z)]
  · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [entropy_integrand_order hx h hy' hu, mul_nonneg (mul_nonneg hb.le hx) (sq_nonneg z)]

namespace EntropyBounds

variable (hf : EntropyBounds M f) (hg : EntropyBounds M g)
include hf

theorem integrable_mul_iff {ψ : ℝ → ℝ} :
    Integrable (fun z => f z * ψ z) ↔ Integrable ψ (law f) := by
  rw [law, integrable_withDensity_iff_integrable_smul' hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul]

theorem integral_mul (ψ : ℝ → ℝ) :
    (∫ z, f z * ψ z) = ∫ z, ψ z ∂law f := by
  rw [law, integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul]

theorem integrable : Integrable f := by
  have := hf.probability
  simpa using hf.integrable_mul_iff.mpr (integrable_const (μ := law f) (1 : ℝ))

theorem integrable_entropy : Integrable (fun x => f x * log (f x)) := by
  have hi := hf.integrable_mul_iff.mpr hf.finitePower
  have hg := integrable_exp_neg_mul_sq (b := 1) one_pos
  refine (((hf.integrable.const_mul M).fun_add hi).fun_add hg).mono'
    (hf.measurable.mul hf.measurable.log).aestronglyMeasurable ?_
  filter_upwards with x
  simpa only [Real.norm_eq_abs, zero_mul, sub_zero, add_zero, zero_add, one_mul,
    neg_zero, exp_zero, abs_of_nonneg (hf.nonneg x)] using
    entropy_integrand_bound (hf.nonneg x) le_rfl (hf.bound x) ((hf.nonneg x).trans (hf.bound x))
      (A := 0) le_rfl one_pos x

include hg in
theorem entropy_sub_le (hA : 0 ≤ A) (hb : 0 < b) :
    |entropy f - entropy g| ≤ (M + A) * (∫ x, |f x - g x|) +
      b * ((∫ x, x ^ 2 ∂law f) + ∫ x, x ^ 2 ∂law g) +
      exp (-A) * ∫ x : ℝ, exp (-b * x ^ 2) := by
  have hi := (hf.integrable.sub hg.integrable).abs.const_mul (M + A)
  have hj := hf.integrable_mul_iff.mpr hf.finitePower
  have hk := hg.integrable_mul_iff.mpr hg.finitePower
  have hl := (hj.fun_add hk).const_mul b
  have hm := (integrable_exp_neg_mul_sq hb).const_mul (exp (-A))
  rw [entropy, entropy, neg_sub_neg, abs_sub_comm,
    ← integral_sub hf.integrable_entropy hg.integrable_entropy]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((hi.fun_add hl).fun_add hm) ?_).trans_eq ?_
  · exact ae_of_all _ fun x =>
      entropy_integrand_bound (hf.nonneg x) (hg.nonneg x) (hf.bound x) (hg.bound x) hA hb x
  · rw [integral_add (hi.fun_add hl) hm, integral_add hi hl, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add hj hk, hf.integral_mul,
      hg.integral_mul]
    rfl

end EntropyBounds
end UnifBest
