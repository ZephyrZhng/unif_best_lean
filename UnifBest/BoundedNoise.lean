module

public import UnifBest.Model
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Bounded symmetric noise

The test-density upper bound used in the support comparison needs finite
entropy and second moment. An even probability density bounded by its value
at zero has finite entropy as soon as it has finite second moment.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace UnifBest

/-- A symmetric density with finite second moment and a global maximum at zero. -/
structure BoundedNoise (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ z, 0 ≤ f z
  probability : IsProbabilityMeasure (law f)
  symmetric : ∀ z, f z = f (-z)
  finitePower : Integrable (fun z : ℝ => z ^ 2) (law f)
  le_zero : ∀ z, f z ≤ f 0

variable {v : ℝ} {f : ℝ → ℝ}

private theorem abs_eq_of_symmetric (hs : ∀ z, f z = f (-z)) (x : ℝ) : f |x| = f x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, ← hs x]

namespace IsNoise

variable (h : IsNoise v f)
include h

theorem abs_eq (x : ℝ) : f |x| = f x := abs_eq_of_symmetric h.symmetric x

/-- The chord from `-y` to `y` has constant log-height. -/
theorem antitoneOn : AntitoneOn f (Ici 0) := by
  intro x hx y _ hxy
  rcases (h.nonneg y).eq_or_lt with hy | hy
  · rw [← hy]
    exact h.nonneg x
  have hs : x ∈ segment ℝ (-y) y :=
    Icc_subset_segment ⟨(neg_nonpos.mpr (le_trans hx hxy)).trans hx, hxy⟩
  have hneg : 0 < f (-y) := by rwa [← h.symmetric y]
  have hpos : 0 < f x := h.logConcave.1.segment_subset hneg hy hs
  apply (Real.log_le_log_iff hy hpos).mp
  simpa only [← h.symmetric y, min_self] using h.logConcave.ge_on_segment hneg hy hs

theorem le_zero (x : ℝ) : f x ≤ f 0 := by
  rw [← h.abs_eq x]
  exact h.antitoneOn le_rfl (abs_nonneg x) (abs_nonneg x)

theorem boundedNoise : BoundedNoise f :=
  ⟨h.measurable, h.nonneg, h.probability, h.symmetric, h.finitePower, h.le_zero⟩

end IsNoise

namespace BoundedNoise

variable (h : BoundedNoise f)
include h

theorem abs_eq (x : ℝ) : f |x| = f x := abs_eq_of_symmetric h.symmetric x

theorem integrable_mul_iff {g : ℝ → ℝ} :
    Integrable (fun z => f z * g z) ↔ Integrable g (law f) := by
  rw [law, integrable_withDensity_iff_integrable_smul' h.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

theorem integral_mul (g : ℝ → ℝ) :
    (∫ z, f z * g z) = ∫ z, g z ∂law f := by
  rw [law, integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

theorem integrable : Integrable f := by
  let := h.probability
  simpa using h.integrable_mul_iff.mpr (integrable_const (μ := law f) (1 : ℝ))

theorem integral : (∫ z, f z) = 1 := by
  let := h.probability
  simpa using h.integral_mul (fun _ => 1)

/-- The mean vanishes by reflection about zero. -/
theorem mean_zero : (∫ z : ℝ, z ∂law f) = 0 := by
  have hs := integral_neg_eq_self (fun z : ℝ => f z * z) volume
  simp only [← h.symmetric, mul_neg, integral_neg] at hs
  rw [← h.integral_mul]
  linarith only [hs]

theorem integrable_absMoment {k : ℕ} (hk : k = 1 ∨ k = 2) :
    Integrable (fun z : ℝ => |z| ^ k) (law f) := by
  let := h.probability
  rcases hk with rfl | rfl
  · refine (h.finitePower.add (integrable_const (1 : ℝ))).mono' (by fun_prop) ?_
    exact Filter.Eventually.of_forall fun x => by
      simp only [pow_one, Real.norm_eq_abs, abs_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  · simpa only [sq_abs] using h.finitePower

/-- A Gaussian lower bound for the entropy integrand uses only the finite
second moment. The upper bound follows from the peak. -/
theorem integrable_entropy : Integrable (fun z => f z * Real.log (f z)) := by
  have hgauss : Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hlo := ((h.integrable_mul_iff.mpr h.finitePower).add hgauss).neg
  have hhi := h.integrable.mul_const (Real.log (f 0))
  refine integrable_of_le_of_le (h.measurable.mul h.measurable.log).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_) hlo hhi
  · change -(f x * x ^ 2 + Real.exp (-(x ^ 2))) ≤ f x * Real.log (f x)
    rcases (h.nonneg x).eq_or_lt with hx | hx
    · simpa [← hx] using (Real.exp_pos (-(x ^ 2))).le
    have ht := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-(x ^ 2))) hx)
    rw [Real.log_div (Real.exp_pos _).ne' hx.ne', Real.log_exp] at ht
    have hb := mul_le_mul_of_nonneg_right ht hx.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at hb
    nlinarith
  · rcases (h.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (h.le_zero x)) hx.le

theorem integral_Ioi : (∫ z in Ioi 0, f z) = 1 / 2 := by
  have he := integral_comp_abs (f := f)
  simp only [h.abs_eq, h.integral] at he
  linarith

theorem entropy_Ioi : (∫ z in Ioi 0, f z * Real.log (f z)) = -entropy f / 2 := by
  have he := integral_comp_abs (f := fun z => f z * Real.log (f z))
  simp only [h.abs_eq] at he
  unfold entropy
  linarith

theorem absMoment_Ioi (k : ℕ) :
    (∫ z in Ioi (0 : ℝ), f z * z ^ k) = absMoment f k / 2 := by
  have he := integral_comp_abs (f := fun z => f z * z ^ k)
  simp only [h.abs_eq] at he
  rw [absMoment, ← h.integral_mul]
  linarith

end BoundedNoise

end UnifBest
