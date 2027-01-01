module

public import UnifBest.UniformChannel
public import UnifBest.Jacobi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues

/-!
# Integrating the spatial Jacobi product

The two series of logarithms have equal integrals on the symmetric period.
Translating one series by the odd integers partitions the positive half-line.
To evaluate the resulting integral, split `log (1 + x)` into a difference of
two logarithms whose negations have nonnegative power series.
-/

public section

open MeasureTheory Real Set Filter

namespace UnifBest

variable {a ρ : ℝ}

/-- Integrating the positive power series for `-log (1 - exp (-a * y))`
reduces the integral to the Basel sum. -/
theorem integral_neg_log_one_sub_exp (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), -log (1 - exp (-a * y))) = π ^ 2 / (6 * a) := by
  let F (n : ℕ) (y : ℝ) := exp (-((n : ℝ) + 1) * a * y) / ((n : ℝ) + 1)
  have hn (n : ℕ) : -((n : ℝ) + 1) * a < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) ha
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (hn n) 0).integrable.div_const _
  have hb : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hs : HasSum (fun n => ∫ y in Ioi (0 : ℝ), F n y) (π ^ 2 / (6 * a)) := by
    rw [show π ^ 2 / (6 * a) = π ^ 2 / 6 / a by ring]
    apply (hb.div_const a).congr_fun
    intro n
    dsimp [F]
    rw [integral_div, integral_exp_mul_Ioi (hn n), mul_zero, exp_zero]
    field_simp
  have hs' : Summable (fun n => ∫ y in Ioi (0 : ℝ), ‖F n y‖) := by
    have hnorm (n : ℕ) (y : ℝ) : ‖F n y‖ = F n y :=
      Real.norm_of_nonneg (by unfold F; positivity)
    simp_rw [hnorm]
    exact hs.summable
  have hp (y : ℝ) (hy : 0 < y) :
      HasSum (fun n => F n y) (-log (1 - exp (-a * y))) := by
    have hx : |exp (-a * y)| < 1 := by
      rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hy
    apply (hasSum_pow_div_log_of_abs_lt_one hx).congr_fun
    intro n
    dsimp [F]
    rw [← exp_natCast_mul, Nat.cast_add, Nat.cast_one]
    ring_nf
  refine Eq.trans ?_ ((hasSum_integral_of_summable_integral_norm hi hs').unique hs)
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => (hp y hy).tsum_eq.symm

theorem integrableOn_neg_log_one_sub_exp (ha : 0 < a) :
    IntegrableOn (fun y => -log (1 - exp (-a * y))) (Ioi (0 : ℝ)) := by
  by_contra h
  have hn : 0 < π ^ 2 / (6 * a) := by positivity
  exact hn.ne (by rw [← integral_neg_log_one_sub_exp ha]; exact (integral_undef h).symm)

/-- The contribution of a reflected pair of spatial factors to the average. -/
theorem integral_log_one_add_exp (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), log (1 + exp (-a * y))) = π ^ 2 / (12 * a) := by
  have ha' : 0 < 2 * a := by positivity
  have he (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      log (1 + exp (-a * y)) = -log (1 - exp (-a * y)) - -log (1 - exp (-(2 * a) * y)) := by
    have hp : 0 < 1 - exp (-a * y) := sub_pos.mpr
      (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hy))
    rw [show -(2 * a) * y = -a * y + -a * y by ring, exp_add,
      show 1 - exp (-a * y) * exp (-a * y) =
        (1 - exp (-a * y)) * (1 + exp (-a * y)) by ring, log_mul hp.ne' (by positivity)]
    ring
  calc
    _ = ∫ y in Ioi (0 : ℝ), -log (1 - exp (-a * y)) - -log (1 - exp (-(2 * a) * y)) :=
      setIntegral_congr_fun measurableSet_Ioi he
    _ = _ := by
      rw [integral_sub (integrableOn_neg_log_one_sub_exp ha)
        (integrableOn_neg_log_one_sub_exp ha'), integral_neg_log_one_sub_exp ha,
        integral_neg_log_one_sub_exp ha']
      ring

theorem integrableOn_log_one_add_exp (ha : 0 < a) :
    IntegrableOn (fun y => log (1 + exp (-a * y))) (Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).integrable.mono'
    ((show Continuous (fun y => 1 + exp (-a * y)) by fun_prop).log
      (fun _ => by positivity)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (log_nonneg (le_add_of_nonneg_right (exp_pos _).le))]
  linarith [log_le_sub_one_of_pos (show 0 < 1 + exp (-a * y) by positivity)]

/-- The logarithms of the spatial factors are summable for arbitrary
translations, since their size is bounded by a geometric sequence. -/
theorem summable_spatial_log (ha : 0 < a) (y : ℝ) :
    Summable fun n : ℕ => log (1 + exp (-a * (2 * (n : ℝ) + 1 + y))) := by
  have hg := (summable_geometric_of_lt_one (exp_pos (-2 * a)).le
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) ha))).mul_left (exp (-a * (1 + y)))
  refine Summable.of_nonneg_of_le (fun _ => log_nonneg (le_add_of_nonneg_right (exp_pos _).le))
    (fun n => ?_) hg
  rw [← exp_natCast_mul, ← exp_add,
    show -a * (1 + y) + n * (-2 * a) = -a * (2 * (n : ℝ) + 1 + y) by ring]
  linarith [log_le_sub_one_of_pos
    (show 0 < 1 + exp (-a * (2 * (n : ℝ) + 1 + y)) by positivity)]

/-- The intervals centered at odd positive integers form a partition of the
positive half-line up to their endpoints. -/
theorem hasSum_odd_translates {g : ℝ → ℝ} (hc : Continuous g) (hn : ∀ y, 0 ≤ g y)
    (hi : IntegrableOn g (Ioi 0)) :
    HasSum (fun n : ℕ => ∫ y in (-1 : ℝ)..1, g (2 * (n : ℝ) + 1 + y))
      (∫ y in Ioi (0 : ℝ), g y) := by
  let b (n : ℕ) := 2 * (n : ℝ)
  have ht : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have he (n : ℕ) : (∫ y in (-1 : ℝ)..1, g (2 * (n : ℝ) + 1 + y)) =
      ∫ y in b n..b (n + 1), g y := by
    rw [intervalIntegral.integral_comp_add_left, add_neg_cancel_right]
    dsimp [b]
    rw [Nat.cast_add, Nat.cast_one, show 2 * (n : ℝ) + 1 + 1 = 2 * ((n : ℝ) + 1) by ring]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n =>
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun y => hn _))]
  refine (intervalIntegral_tendsto_integral_Ioi 0 hi ht).congr' (Eventually.of_forall fun n => ?_)
  simp_rw [he]
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (f := g) (a := b) (fun k _ => hc.intervalIntegrable _ _)]
  simp [b]

/-- The integral and the series may be exchanged by absolute convergence.
In fact, each summand is nonnegative and the sum of its integrals is the
integral over the positive half-line. -/
theorem integral_odd_translates {g : ℝ → ℝ} (hc : Continuous g) (hn : ∀ y, 0 ≤ g y)
    (hi : IntegrableOn g (Ioi 0)) :
    (∫ y in (-1 : ℝ)..1, ∑' n : ℕ, g (2 * (n : ℝ) + 1 + y)) =
      ∫ y in Ioi (0 : ℝ), g y := by
  let F (n : ℕ) (y : ℝ) := g (2 * (n : ℝ) + 1 + y)
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hs := hasSum_odd_translates hc hn hi
  simp_rw [intervalIntegral.integral_of_le hle] at hs ⊢
  have hF (n : ℕ) : IntegrableOn (F n) (Ioc (-1) 1) :=
    (hc.comp (continuous_const.add continuous_id')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm : Summable (fun n => ∫ y in Ioc (-1 : ℝ) 1, ‖F n y‖) := by
    have he (n : ℕ) (y : ℝ) : ‖F n y‖ = F n y := Real.norm_of_nonneg (hn _)
    simp_rw [he]
    exact hs.summable
  exact (hasSum_integral_of_summable_integral_norm hF hnorm).unique hs

/-- The positive odd translates contribute the entire half-line integral. -/
theorem integral_spatial_log (hρ : 0 < ρ) :
    (∫ y in (-1 : ℝ)..1, ∑' n : ℕ, log (1 + exp (-4 * ρ * (2 * (n : ℝ) + 1 + y)))) =
      π ^ 2 / (48 * ρ) := by
  have ha : 0 < 4 * ρ := by positivity
  have hc : Continuous (fun y => log (1 + exp (-(4 * ρ) * y))) :=
    (show Continuous (fun y => 1 + exp (-(4 * ρ) * y)) by fun_prop).log (fun _ => by positivity)
  simp_rw [neg_mul (4 : ℝ) ρ]
  rw [integral_odd_translates hc (fun _ => log_nonneg (le_add_of_nonneg_right (exp_pos _).le))
    (integrableOn_log_one_add_exp ha), integral_log_one_add_exp ha]
  ring

/-- The second formula in (37), using the spatial Jacobi product in logarithmic form. -/
theorem uniformJ_spatial (hρ : 0 < ρ) :
    uniformJ ρ = π ^ 2 / (48 * ρ) - lambert (8 * ρ) := by
  let F (y : ℝ) := ∑' n : ℕ, log (1 + exp (-4 * ρ * (2 * (n : ℝ) + 1 + y)))
  have hF : (∫ y in (-1 : ℝ)..1, F y) = π ^ 2 / (48 * ρ) := integral_spatial_log hρ
  have hF' : (∫ y in (-1 : ℝ)..1, F (-y)) = π ^ 2 / (48 * ρ) := by
    rw [intervalIntegral.integral_comp_neg, neg_neg, hF]
  have hi (g : ℝ → ℝ) (hg : (∫ y in (-1 : ℝ)..1, g y) = π ^ 2 / (48 * ρ)) :
      IntervalIntegrable g volume (-1) 1 := by
    by_contra h
    rw [intervalIntegral.integral_undef h] at hg
    exact (show 0 < π ^ 2 / (48 * ρ) by positivity).ne hg
  have he : uniformLoss ρ 1 = fun y => -lambert (8 * ρ) + F y + F (-y) := by
    funext y
    simpa only [F, sub_eq_add_neg] using jacobi_spatial hρ y
  have hJ := uniformLoss_expectation hρ (show (0 : ℝ) < 1 by norm_num)
  rw [integral_uniformLaw one_pos, one_pow, mul_one, mul_one, he,
    intervalIntegral.integral_add (intervalIntegrable_const.add (hi F hF))
      (hi (fun y => F (-y)) hF'),
    intervalIntegral.integral_add intervalIntegrable_const (hi F hF),
    intervalIntegral.integral_const, smul_eq_mul, hF, hF'] at hJ
  rw [← hJ]
  ring

end UnifBest
