module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Truncated exponential moments for Lemma 7

The normalized level `r` is uniform on the open unit interval. Thus
`-log r` has exponential survival function. We integrate that survival
function with polynomial weights up to `b`, accounting for the atom at
the truncation point.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal

noncomputable section

namespace UnifBest

/-- The truncated waiting time divided by the probability of arrival
before time `b`. -/
def truncated (b r : ℝ) : ℝ := min (-log r) b / (1 - exp (-b))

variable {b r y : ℝ}

/-- The survival function of an exponential random variable of rate one
realized on the same space as the superlevel radius. -/
theorem neg_log_survival (hy : 0 ≤ y) :
    volume.restrict (Ioo (0 : ℝ) 1) {r | y < -log r} = ENNReal.ofReal (exp (-y)) := by
  have hm : MeasurableSet {r | y < -log r} := measurableSet_lt (measurable_const (a := y))
    (measurable_id' (α := ℝ)).log.neg
  have he : {r | y < -log r} ∩ Ioo (0 : ℝ) 1 = Ioo 0 (exp (-y)) := by
    ext r
    have hs (hr : 0 < r) : y < -log r ↔ r < exp (-y) := by
      rw [← log_lt_iff_lt_exp hr]
      constructor <;> intro h <;> linarith
    exact ⟨fun hr => ⟨hr.2.1, (hs hr.2.1).mp hr.1⟩, fun hr =>
      ⟨(hs hr.1).mpr hr.2, hr.1, hr.2.trans_le (exp_le_one_iff.mpr (neg_nonpos.mpr hy))⟩⟩
  rw [Measure.restrict_apply hm, he, volume_Ioo, sub_zero]

theorem arrival_prob_pos (hb : 0 < b) : 0 < 1 - exp (-b) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))

theorem measurable_truncated (b : ℝ) : Measurable (truncated b) :=
  (measurable_id'.log.neg.min measurable_const).div_const _

theorem truncated_nonneg (hb : 0 < b) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ truncated b r :=
  div_nonneg (le_min (neg_nonneg.mpr (log_nonpos hr.1.le hr.2.le)) hb.le)
    (arrival_prob_pos hb).le

theorem truncated_le (hb : 0 < b) (r : ℝ) : truncated b r ≤ b / (1 - exp (-b)) :=
  div_le_div_of_nonneg_right (min_le_right _ _) (arrival_prob_pos hb).le

theorem integrable_truncated_pow (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun r => truncated b r ^ k) (Ioo (0 : ℝ) 1) := by
  refine IntegrableOn.of_bound (by simp) ((measurable_truncated b).pow_const k).aestronglyMeasurable
    ((b / (1 - exp (-b))) ^ k) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (truncated_nonneg hb hr) k)]
  exact pow_le_pow_left₀ (truncated_nonneg hb hr) (truncated_le hb r) k

private theorem capped_survival (b : ℝ) (hy : 0 < y) :
    volume.restrict (Ioo (0 : ℝ) 1) {r | y < min (-log r) b} =
      if y < b then ENNReal.ofReal (exp (-y)) else 0 := by
  by_cases h : y < b
  · simpa only [lt_min_iff, h, and_true, ite_true] using neg_log_survival hy.le
  · simp [lt_min_iff, h]

/-- The tail integral formula used in the proof of Lemma 7, at every
positive integer order. -/
theorem truncated_moment (hb : 0 < b) (k : ℕ) :
    (∫ r in Ioo (0 : ℝ) 1, truncated b r ^ (k + 1)) =
      ((k : ℝ) + 1) * (∫ y in (0 : ℝ)..b, y ^ k * exp (-y)) /
        (1 - exp (-b)) ^ (k + 1) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let X := fun r : ℝ => min (-log r) b
  have hx : Measurable X := measurable_id'.log.neg.min measurable_const
  have hn : 0 ≤ᵐ[μ] X := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact le_min (neg_nonneg.mpr (log_nonpos hr.1.le hr.2.le)) hb.le
  have hp : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ y ^ k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact pow_nonneg (le_of_lt hy) k
  have hc := lintegral_comp_eq_lintegral_meas_lt_mul (g := fun y => y ^ k) μ hn hx.aemeasurable
    (fun t _ => (continuous_id'.pow k).intervalIntegrable 0 t) hp
  have hi : (∫⁻ y in Ioi (0 : ℝ), μ {r | y < X r} * ENNReal.ofReal (y ^ k)) =
      ∫⁻ y in Ioc (0 : ℝ) b, ENNReal.ofReal (y ^ k * exp (-y)) := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← Iio_inter_Ioi,
      ← setLIntegral_indicator measurableSet_Iio]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [μ, X, capped_survival b (show 0 < y from hy), indicator, mem_Iio]
    split
    · rw [mul_comm, ENNReal.ofReal_mul (pow_nonneg (le_of_lt hy) k)]
    · simp
  rw [hi] at hc
  simp only [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero] at hc
  have hn' : 0 ≤ᵐ[μ] fun r => X r ^ (k + 1) / ((k : ℝ) + 1) :=
    hn.mono fun _ hr => div_nonneg (pow_nonneg hr _) (by positivity)
  have hp' : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] fun y => y ^ k * exp (-y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact mul_nonneg (pow_nonneg hy.1.le k) (exp_pos _).le
  have hv : (∫ r, X r ^ (k + 1) / ((k : ℝ) + 1) ∂μ) =
      ∫ y in (0 : ℝ)..b, y ^ k * exp (-y) := by
    rw [intervalIntegral.integral_of_le hb.le, integral_eq_lintegral_of_nonneg_ae hn'
      ((hx.pow_const _).div_const _).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hp' (by fun_prop), hc]
  rw [integral_div, div_eq_iff (by positivity)] at hv
  simp only [truncated, div_pow, integral_div]
  exact congrArg (· / (1 - exp (-b)) ^ (k + 1)) (hv.trans (mul_comm _ _))

private theorem exp_integral_zero (b : ℝ) :
    (∫ y in (0 : ℝ)..b, y ^ 0 * exp (-y)) = 1 - exp (-b) := by
  simp only [pow_zero, one_mul, intervalIntegral.integral_comp_neg exp, integral_exp,
    neg_zero, exp_zero]

private theorem exp_integral_succ (b : ℝ) (k : ℕ) :
    (∫ y in (0 : ℝ)..b, y ^ (k + 1) * exp (-y)) =
      ((k : ℝ) + 1) * (∫ y in (0 : ℝ)..b, y ^ k * exp (-y)) -
        b ^ (k + 1) * exp (-b) := by
  have hu (x : ℝ) : HasDerivAt (fun y => y ^ (k + 1)) (((k : ℝ) + 1) * x ^ k) x := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_def, mul_one] using
      (hasDerivAt_id' x).pow (k + 1)
  have hv (x : ℝ) : HasDerivAt (fun y => -exp (-y)) (exp (-x)) x := by
    simpa [Pi.neg_def] using (hasDerivAt_id' x).neg.exp.neg
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hu x) (fun x _ => hv x)
    ((show Continuous (fun y : ℝ => ((k : ℝ) + 1) * y ^ k) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun y : ℝ => exp (-y)) by fun_prop).intervalIntegrable _ _)]
  simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, mul_neg, mul_assoc,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  ring

/-- Normalization restores unit mean after truncation. -/
theorem truncated_mean (hb : 0 < b) :
    (∫ r in Ioo (0 : ℝ) 1, truncated b r) = 1 := by
  simpa only [Nat.zero_add, pow_one, Nat.cast_zero, zero_add, one_mul,
    exp_integral_zero, div_self (arrival_prob_pos hb).ne'] using truncated_moment hb 0

theorem truncated_sq (hb : 0 < b) :
    (∫ r in Ioo (0 : ℝ) 1, truncated b r ^ 2) =
      2 * (1 - (1 + b) * exp (-b)) / (1 - exp (-b)) ^ 2 := by
  rw [truncated_moment hb 1, exp_integral_succ b 0, exp_integral_zero]
  push_cast
  ring

theorem truncated_cube (hb : 0 < b) :
    (∫ r in Ioo (0 : ℝ) 1, truncated b r ^ 3) =
      6 * (1 - (1 + b + b ^ 2 / 2) * exp (-b)) / (1 - exp (-b)) ^ 3 := by
  rw [truncated_moment hb 2, exp_integral_succ b 1, exp_integral_succ b 0, exp_integral_zero]
  push_cast
  ring

end UnifBest
