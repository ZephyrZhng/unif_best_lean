module

public import UnifBest.BoundedTest
import UnifBest.GaussianTest

/-!
# A test density with minimum expected potential at zero

Write the logarithm of an unnormalized test density as a potential
minus a quadratic. If shifts increase its expected potential under
the noise, centering cancels the cross term and bounds every symbol
cost by its value at zero. No log-concavity assumption is needed.
-/

public section

open Real MeasureTheory Set
open scoped ENNReal

namespace UnifBest.BoundedNoise

variable {f D T : ℝ → ℝ} {l C c : ℝ} (h : BoundedNoise f)
include h

private theorem shifted_power (x : ℝ) :
    Integrable (fun z => (x + z) ^ 2) (law f) ∧
    (∫ z, (x + z) ^ 2 ∂law f) = x ^ 2 + ∫ z, z ^ 2 ∂law f := by
  have := h.probability
  have h₁ := (integrable_id_of_secondMoment h.finitePower).const_mul (2*x)
  have h₀ := integrable_const (μ := law f) (x^2)
  rw [show (fun z : ℝ => (x + z)^2) = (fun z => x^2 + 2*x*z + z^2) from by
    funext z; ring]
  refine ⟨(h₀.add h₁).add h.finitePower, ?_⟩
  rw [integral_add (h₀.fun_add h₁) h.finitePower, integral_add h₀ h₁,
    integral_const, probReal_univ, one_smul, integral_const_mul, h.mean_zero, mul_zero, add_zero]

theorem shift_certificate (hT : Measurable T) (hpos : ∀ z, 0 < T z) (hi : Integrable T)
    (hlog : ∀ z, log (T z) = D z - l * z ^ 2)
    (hD : ∀ y, |D y| ≤ C * (1 + y ^ 2))
    (hs : ∀ x : ℝ, (∫ z, D z ∂law f) ≤ ∫ z, D (x + z) ∂law f)
    (hc : (∫ z, log (f z) - log (T z) ∂law f) + log (∫ z, T z) ≤ c) :
    penalizedCapacity l (law f) ≤ c := by
  have := h.probability
  let Z := ∫ z, T z
  let q := fun y => T y / Z
  have hZ : 0 < Z := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (hpos z).le) hi).mpr
    have he : Function.support T = Set.univ := Set.eq_univ_of_forall fun z => (hpos z).ne'
    rw [he]
    simp
  have hq : ∀ z, 0 < q z := fun z => div_pos (hpos _) hZ
  have hp : IsProbabilityMeasure (law q) := by
    constructor
    rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const Z) (ae_of_all _ fun y => (hq y).le),
      integral_div, div_self hZ.ne', ENNReal.ofReal_one]
  have hqlog (y : ℝ) : log (q y) = D y - l * y ^ 2 - log Z := by
    rw [show q y = T y / Z from rfl, log_div (hpos y).ne' hZ.ne', hlog]
  have hg (y : ℝ) : |log (q y)| ≤ (C + |l| + |log Z|) * (1 + y ^ 2) := by
    rw [hqlog]
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    linarith only [hD y, abs_nonneg l, mul_nonneg (abs_nonneg (log Z)) (sq_nonneg y)]
  refine h.penalizedCapacity_le_of_test (hT.div_const _) hq hp hg (fun x => ?_)
  have hm : Measurable D := by
    rw [show D = fun z => log (T z) + l * z ^ 2 by ext z; rw [hlog, sub_add_cancel]]
    fun_prop
  have hd (a : ℝ) : Integrable (fun z => D (a + z)) (law f) := by
    refine (((integrable_const (1 : ℝ)).add (h.shifted_power a).1).const_mul C).mono'
      ((hm.comp (measurable_const.add measurable_id')).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    simpa only [Real.norm_eq_abs, Pi.add_apply] using hD (a + z)
  have hd₀ : Integrable D (law f) := by simpa using hd 0
  have hf := h.integrable_mul_iff.mp h.integrable_entropy
  simp only [hlog] at hc
  rw [integral_sub hf (show Integrable (fun z => D z - l * z ^ 2) (law f) from hd₀.sub (h.finitePower.const_mul l)),
    integral_sub hd₀ (h.finitePower.const_mul l), integral_const_mul] at hc
  change symbolCost l f q x ≤ c
  simp only [symbolCost, entropy, neg_neg, h.integral_mul (fun z => log (f z)), hqlog]
  rw [integral_sub (show Integrable (fun z => D (x + z) - l * (x + z)^2) (law f) from (hd x).sub ((h.shifted_power x).1.const_mul l)) (integrable_const _),
    integral_sub (hd x) ((h.shifted_power x).1.const_mul l), integral_const_mul,
    (h.shifted_power x).2, integral_const, probReal_univ, one_smul]
  change _ + log Z ≤ c at hc
  linarith only [hs x, hc]

end UnifBest.BoundedNoise
