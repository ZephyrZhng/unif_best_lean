module

public import UnifBest.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Periodized Gaussian and the uniform channel's test density

The periodized sum converges uniformly on each bounded interval. Partitioning
the line into translates of a period gives normalization of the test density.
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace UnifBest

def theta (l v s : ℝ) : ℝ :=
  ∑' k : ℤ, exp (-l * (s + 2 * (k : ℝ) * v) ^ 2)

def uniformTest (l v y : ℝ) : ℝ :=
  exp (-l * y ^ 2) / (2 * v * theta l v y)

def uniformLoss (l v y : ℝ) : ℝ := l * y ^ 2 + log (theta l v y)

variable {l v : ℝ}

private theorem theta_majorant (hl : 0 < l) (hv : 0 < v) (R : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ k : ℤ, ∀ s : ℝ, |s| ≤ R →
      exp (-l * (s + 2 * (k : ℝ) * v) ^ 2) ≤ u k := by
  let r := exp (-l * v ^ 2)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hl) (pow_pos hv 2))
  have hg := summable_geometric_of_lt_one (Real.exp_pos _).le hr
  let C := exp (l * (R ^ 2 + v ^ 2))
  refine ⟨fun k => C * r ^ k.natAbs, ?_, ?_⟩
  · rw [summable_int_iff_summable_nat_and_neg]
    simpa [r] using hg.mul_left C
  intro k s hs
  dsimp only [C, r]
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  have ha : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [ha]
  have hk := sq_nonneg (|(k : ℝ)| - 1)
  rw [sub_sq, sq_abs] at hk
  have hk' := mul_nonneg hk (sq_nonneg v)
  have h : -(s + 2 * (k : ℝ) * v) ^ 2 ≤ (R ^ 2 + v ^ 2) - |(k : ℝ)| * v ^ 2 := by
    nlinarith [sq_nonneg (s + (k : ℝ) * v), sq_le_sq.mpr (hs.trans (le_abs_self R)),
      sq_nonneg ((k : ℝ) * v), sq_nonneg v]
  linarith [mul_le_mul_of_nonneg_left h hl.le]

theorem theta_summable (hl : 0 < l) (hv : 0 < v) (s : ℝ) :
    Summable (fun k : ℤ => exp (-l * (s + 2 * (k : ℝ) * v) ^ 2)) := by
  obtain ⟨_, hu, hub⟩ := theta_majorant hl hv |s|
  exact hu.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => hub k s le_rfl)

theorem theta_pos (hl : 0 < l) (hv : 0 < v) (s : ℝ) : 0 < theta l v s :=
  (theta_summable hl hv s).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem theta_continuous (hl : 0 < l) (hv : 0 < v) : Continuous (theta l v) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let R := |y| + 1
  obtain ⟨u, hu, hub⟩ := theta_majorant hl hv R
  have hc : ContinuousOn (theta l v) {s | |s| ≤ R} := by
    refine continuousOn_tsum (fun i => ?_) hu (fun k s hs => ?_)
    · fun_prop
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hub k s hs
  exact hc.continuousAt (continuousAt_id.abs.preimage_mem_nhds
    (Iic_mem_nhds (lt_add_one |y|)))

theorem theta_periodic (_hl : 0 < l) (_hv : 0 < v) :
    Function.Periodic (theta l v) (2 * v) := by
  intro s
  unfold theta
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun k => exp (-l * (s + 2 * (k : ℝ) * v) ^ 2))]
  apply tsum_congr
  intro k
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  ring_nf

theorem theta_even (l v : ℝ) : Function.Even (theta l v) := by
  intro s
  unfold theta
  rw [← (Equiv.neg ℤ).tsum_eq (fun k => exp (-l * (s + 2 * (k : ℝ) * v) ^ 2))]
  apply tsum_congr
  intro k
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring_nf

theorem theta_scale (l v s : ℝ) : theta l v (v * s) = theta (l * v ^ 2) 1 s := by
  apply tsum_congr
  intro k
  ring_nf

theorem uniformTest_pos (hl : 0 < l) (hv : 0 < v) (y : ℝ) : 0 < uniformTest l v y :=
  div_pos (Real.exp_pos _) (mul_pos (mul_pos two_pos hv) (theta_pos hl hv y))

theorem uniformTest_continuous (hl : 0 < l) (hv : 0 < v) : Continuous (uniformTest l v) :=
  (show Continuous (fun y : ℝ => exp (-l * y ^ 2)) by fun_prop).div
    (continuous_const.mul (theta_continuous hl hv))
    (fun y => (mul_pos (mul_pos two_pos hv) (theta_pos hl hv y)).ne')

theorem uniformTest_measurable (hl : 0 < l) (hv : 0 < v) : Measurable (uniformTest l v) :=
  (uniformTest_continuous hl hv).measurable

theorem uniformTest_even (l v : ℝ) : Function.Even (uniformTest l v) := by
  intro y
  simp only [uniformTest, neg_sq, theta_even l v y]

theorem uniformLoss_even (l v : ℝ) : Function.Even (uniformLoss l v) := by
  intro y
  simp only [uniformLoss, neg_sq, theta_even l v y]

theorem uniformLoss_continuous (hl : 0 < l) (hv : 0 < v) : Continuous (uniformLoss l v) :=
  (show Continuous (fun y : ℝ => l * y ^ 2) by fun_prop).add
    ((theta_continuous hl hv).log fun y => (theta_pos hl hv y).ne')

theorem uniformLoss_scale (l v y : ℝ) : uniformLoss l v (v * y) = uniformLoss (l * v ^ 2) 1 y := by
  rw [uniformLoss, theta_scale, uniformLoss]
  ring

theorem uniformTest_log (hl : 0 < l) (hv : 0 < v) (y : ℝ) :
    log (uniformTest l v y) = -log (2 * v) - uniformLoss l v y := by
  have ht := theta_pos hl hv y
  have hp := mul_pos two_pos hv
  rw [uniformTest, log_div (Real.exp_pos _).ne' (mul_pos hp ht).ne', Real.log_exp,
    log_mul hp.ne' ht.ne', uniformLoss]
  ring

theorem uniformTest_log_growth (hl : 0 < l) (hv : 0 < v) :
    ∃ C : ℝ, ∀ y, |log (uniformTest l v y)| ≤ C * (1 + y^2) := by
  have hp := (theta_periodic hl hv).comp fun x => log (2 * v * x)
  have hc : Continuous ((fun x => log (2 * v * x)) ∘ theta l v) :=
    (continuous_const.mul (theta_continuous hl hv)).log
      (fun y => (mul_pos (mul_pos two_pos hv) (theta_pos hl hv y)).ne')
  obtain ⟨M, hM⟩ := (hp.isBounded_of_continuous (mul_pos two_pos hv).ne' hc).exists_norm_le
  refine ⟨l + M, fun y => ?_⟩
  have hb := hM _ (mem_range_self y)
  simp only [Real.norm_eq_abs, Function.comp_apply] at hb
  have hm := (abs_nonneg _).trans hb
  rw [uniformTest, log_div (Real.exp_pos _).ne'
    (mul_pos (mul_pos two_pos hv) (theta_pos hl hv y)).ne', Real.log_exp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_pos hl, abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_nonneg hm (sq_nonneg y)]

private theorem uniformTest_weighted_integrable (hl : 0 < l) (hv : 0 < v)
    {w : ℝ → ℝ} (hi : Integrable (fun x => w x * exp (-l * x ^ 2))) :
    Integrable (fun x => uniformTest l v x * w x) := by
  have hp := (theta_periodic hl hv).comp fun x => (2 * v * x)⁻¹
  have hc : Continuous ((fun x => (2 * v * x)⁻¹) ∘ theta l v) :=
    (continuous_const.mul (theta_continuous hl hv)).inv₀
      (fun y => (mul_pos (mul_pos two_pos hv) (theta_pos hl hv y)).ne')
  obtain ⟨M, hM⟩ := (hp.isBounded_of_continuous (mul_pos two_pos hv).ne' hc).exists_norm_le
  have h := hi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun y => hM _ (mem_range_self y))
  apply h.congr
  filter_upwards with y
  simp only [Function.comp_apply, uniformTest]
  ring

theorem uniformTest_integrable (hl : 0 < l) (hv : 0 < v) : Integrable (uniformTest l v) := by
  simpa using uniformTest_weighted_integrable hl hv (w := fun _ => 1)
    (by simpa using integrable_exp_neg_mul_sq hl)

theorem uniformTest_second_integrable (hl : 0 < l) (hv : 0 < v) :
    Integrable (fun y => uniformTest l v y * y ^ 2) := by
  apply uniformTest_weighted_integrable hl hv
  simpa using integrable_rpow_mul_exp_neg_mul_sq hl (by norm_num : (-1 : ℝ) < 2)

/-- Decompose the line into the translates of one period. -/
theorem integral_periodization {g : ℝ → ℝ} (hg : Integrable g) (hv : 0 < v) :
    (∫ y, g y) = ∫ s in Ioc (-v) v, ∑' k : ℤ, g (s + k • (2 * v)) := by
  have hd := pairwise_disjoint_Ioc_add_zsmul (-v) (2 * v)
  have sum (f : ℝ → ℝ) (hf : Integrable f) :
      HasSum (fun k : ℤ => ∫ s in Ioc (-v) v, f (s + k • (2 * v))) (∫ y, f y) := by
    have he := hasSum_integral_iUnion (fun i => measurableSet_Ioc) hd hf.integrableOn
    rw [iUnion_Ioc_add_zsmul (mul_pos two_pos hv), setIntegral_univ] at he
    have hc (k : ℤ) : (∫ s in Ioc (-v) v, f (s + k • (2 * v))) =
        ∫ y in Ioc (-v + k • (2 * v)) (-v + (k + 1) • (2 * v)), f y := by
      have hpos : -v ≤ v := by linarith
      rw [← intervalIntegral.integral_of_le hpos, intervalIntegral.integral_comp_add_right,
        intervalIntegral.integral_of_le (add_le_add_left hpos _),
        show -v + (k + 1) • (2 * v) = v + k • (2 * v) by rw [add_smul, one_smul]; ring]
    simp only [hc]
    exact he
  rw [← (sum g hg).tsum_eq]
  exact integral_tsum_of_summable_integral_norm
    (fun k => (hg.comp_add_right (k • (2 * v))).integrableOn)
    (sum _ hg.norm).summable

/-- The conditional lattice probabilities sum to one. -/
theorem uniformTest_periodization (hl : 0 < l) (hv : 0 < v) (s : ℝ) :
    (∑' k : ℤ, uniformTest l v (s + k • (2 * v))) = 1 / (2 * v) := by
  have he (k : ℤ) : uniformTest l v (s + k • (2 * v)) =
      exp (-l * (s + 2 * (k : ℝ) * v) ^ 2) / (2 * v * theta l v s) := by
    rw [uniformTest, (theta_periodic hl hv).zsmul k s, zsmul_eq_mul]
    ring_nf
  simp only [he, tsum_div_const]
  change theta l v s / _ = _
  have := theta_pos hl hv s
  field_simp

theorem uniformTest_integral (hl : 0 < l) (hv : 0 < v) :
    (∫ y, uniformTest l v y) = 1 := by
  rw [integral_periodization (uniformTest_integrable hl hv) hv]
  simp only [uniformTest_periodization hl hv, setIntegral_const,
    Real.volume_real_Ioc_of_le (by linarith : -v ≤ v), smul_eq_mul]
  field_simp
  ring

theorem uniformTest_probability (hl : 0 < l) (hv : 0 < v) :
    IsProbabilityMeasure (law (uniformTest l v)) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (uniformTest_integrable hl hv)
      (ae_of_all _ fun y => (uniformTest_pos hl hv y).le),
    uniformTest_integral hl hv, ENNReal.ofReal_one]

/-- The exponential weights of `eqn:L`. Each exponent is affine in `y`. -/
def latticeScore (l v : ℝ) (k : ℤ) (y : ℝ) :=
  -4 * l * (k : ℝ) * v * ((k : ℝ) * v + y)

theorem latticeScore_hasSum (hl : 0 < l) (hv : 0 < v) (y : ℝ) :
    HasSum (fun k : ℤ => exp (latticeScore l v k y)) (exp (uniformLoss l v y)) := by
  rw [uniformLoss, exp_add, exp_log (theta_pos hl hv _)]
  have he (k : ℤ) : exp (latticeScore l v k y) =
      exp (l * y ^ 2) * exp (-l * (y + 2 * (k : ℝ) * v) ^ 2) := by
    rw [← exp_add, latticeScore]
    ring_nf
  simp only [he]
  exact (theta_summable hl hv y).hasSum.mul_left _

theorem uniformLoss_eq_log_sum (hl : 0 < l) (hv : 0 < v) (y : ℝ) :
    uniformLoss l v y = log (∑' k : ℤ, exp (-4 * l * (k : ℝ) * v * ((k : ℝ) * v + y))) := by
  change uniformLoss l v y = log (∑' k : ℤ, exp (latticeScore l v k y))
  rw [(latticeScore_hasSum hl hv y).tsum_eq, log_exp]

private theorem centered_latticeScore_hasSum (hl : 0 < l) (hv : 0 < v) (y c : ℝ) :
    HasSum (fun k : ℤ => exp (latticeScore l v k y - c)) (exp (uniformLoss l v y - c)) := by
  simp only [exp_sub]
  exact (latticeScore_hasSum hl hv y).div_const c.exp

/-- Convexity of the log-sum-exp in `eqn:L`. Subtract the log of each
normalizing sum before applying the convexity of the exponential termwise. -/
theorem uniformLoss_convex (hl : 0 < l) (hv : 0 < v) :
    ConvexOn ℝ univ (uniformLoss l v) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let L := uniformLoss l v
  have hm (x : ℝ) : HasSum (fun k => exp (latticeScore l v k x - L x)) 1 := by
    simpa only [L, sub_self, exp_zero] using centered_latticeScore_hasSum hl hv x (L x)
  have hleft := centered_latticeScore_hasSum hl hv (a * x + b * y) (a * L x + b * L y)
  have hright := ((hm x).mul_left a).add ((hm y).mul_left b)
  have hle : exp (L (a * x + b * y) - (a * L x + b * L y)) ≤ a * 1 + b * 1 := by
    apply hasSum_le _ hleft hright
    intro k
    have hc := convexOn_exp.2 (mem_univ (latticeScore l v k x - L x))
      (mem_univ (latticeScore l v k y - L y)) ha hb hab
    simp only [smul_eq_mul] at hc
    convert hc using 2
    unfold latticeScore
    linear_combination 4 * l * (k : ℝ) * v * ((k : ℝ) * v) * hab
  rw [mul_one, mul_one, hab, exp_le_one_iff] at hle
  exact sub_nonpos.mp hle


private theorem theta_deriv_bound (hl : 0 < l) {t : ℝ} (ht : 3 * l / 4 < t) (z : ℝ) :
    exp (-t * z ^ 2) * z ^ 2 ≤ (4 / l) * exp (-(l / 2) * z ^ 2) := by
  have he : l / 4 * z ^ 2 ≤ exp ((t - l / 2) * z ^ 2) :=
    (mul_le_mul_of_nonneg_right (show l / 4 ≤ t - l / 2 by linarith) (sq_nonneg z)).trans
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos (-t * z ^ 2)).le
  rw [← Real.exp_add, show -t * z ^ 2 + (t - l / 2) * z ^ 2 = -(l / 2) * z ^ 2 by ring] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith only [hh]

/-- Differentiate the defining series in `λ`. On a neighborhood of `λ > 0`,
the derivative series is dominated by the Gaussian series at `λ / 2`. -/
theorem theta_hasDerivAt (hl : 0 < l) (hv : 0 < v) (s : ℝ) :
    HasDerivAt (fun t => theta t v s)
      (∑' k : ℤ, -(exp (-l * (s + k • (2 * v)) ^ 2) * (s + k • (2 * v)) ^ 2)) l := by
  let z := fun k : ℤ => s + 2 * (k : ℝ) * v
  let g := fun (k : ℤ) (t : ℝ) => exp (-t * z k ^ 2)
  let g' := fun (k : ℤ) (t : ℝ) => -(exp (-t * z k ^ 2) * z k ^ 2)
  have hd (k : ℤ) (t : ℝ) (_ : t ∈ Ioi (3 * l / 4)) : HasDerivAt (g k) (g' k t) t := by
    simpa [g, g', Pi.neg_def] using! (((hasDerivAt_id' t).neg.mul_const (z k ^ 2)).exp)
  have hu := (theta_summable (half_pos hl) hv s).mul_left (4 / l)
  have hu' (k : ℤ) (t : ℝ) (ht : t ∈ Ioi (3 * l / 4)) :
      ‖g' k t‖ ≤ (4 / l) * exp (-(l / 2) * z k ^ 2) := by
    unfold g'
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact theta_deriv_bound hl ht _
  have hx : l ∈ Ioi (3 * l / 4) := by rw [mem_Ioi]; linarith
  have he (k : ℤ) : s + k • (2 * v) = z k := by simp only [z, zsmul_eq_mul]; ring
  simp only [he]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hd hu' hx
    (theta_summable hl hv s) hx

/-- The second moment of the output candidate, expressed by `eqn:Q`. -/
def uniformQ (l v : ℝ) : ℝ := -(1 / (2 * v)) *
  ∫ s in (-v)..v, deriv (fun t => log (theta t v s)) l

theorem uniformTest_finitePower (hl : 0 < l) (hv : 0 < v) :
    Integrable (fun y : ℝ => y ^ 2) (law (uniformTest l v)) := by
  rw [law, integrable_withDensity_iff_integrable_smul'
    (uniformTest_measurable hl hv).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (uniformTest_pos hl hv _).le, smul_eq_mul]
  exact uniformTest_second_integrable hl hv

theorem uniformTest_second_periodization (hl : 0 < l) (hv : 0 < v) (s : ℝ) :
    (∑' k : ℤ, uniformTest l v (s + k • (2 * v)) * (s + k • (2 * v)) ^ 2) =
      -(1 / (2 * v)) * deriv (fun t => log (theta t v s)) l := by
  have hd := (theta_hasDerivAt hl hv s).log (theta_pos hl hv s).ne'
  have he (k : ℤ) : uniformTest l v (s + k • (2 * v)) * (s + k • (2 * v)) ^ 2 =
      (exp (-l * (s + k • (2 * v)) ^ 2) * (s + k • (2 * v)) ^ 2) /
        (2 * v * theta l v s) := by
    rw [uniformTest, (theta_periodic hl hv).zsmul k s, div_mul_eq_mul_div]
  rw [hd.deriv]
  simp only [he, tsum_div_const, tsum_neg]
  ring

theorem uniformTest_secondMoment (hl : 0 < l) (hv : 0 < v) :
    (∫ y : ℝ, y ^ 2 ∂law (uniformTest l v)) = uniformQ l v := by
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (uniformTest_measurable hl hv).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (uniformTest_pos hl hv _).le, smul_eq_mul]
  rw [integral_periodization (uniformTest_second_integrable hl hv) hv, uniformQ,
    intervalIntegral.integral_of_le (by linarith : -v ≤ v), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun s => uniformTest_second_periodization hl hv s)

/-- A periodic test has the same expectation under the candidate output
as it does under one uniform period. -/
theorem uniformTest_integral_periodic (hl : 0 < l) (hv : 0 < v) {F : ℝ → ℝ}
    (hp : Function.Periodic F (2 * v)) (hi : Integrable F (law (uniformTest l v))) :
    (∫ y, F y ∂law (uniformTest l v)) = (1 / (2 * v)) * ∫ s in -v..v, F s := by
  have hm := (uniformTest_measurable hl hv).ennreal_ofReal
  have ht : ∀ᵐ y ∂volume, ENNReal.ofReal (uniformTest l v y) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [law, integrable_withDensity_iff_integrable_smul' hm ht] at hi
  rw [law, integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [ENNReal.toReal_ofReal (uniformTest_pos hl hv _).le, smul_eq_mul] at hi ⊢
  rw [integral_periodization hi hv, intervalIntegral.integral_of_le (neg_le_self hv.le),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  simp only [fun k : ℤ => hp.zsmul k s, tsum_mul_right, uniformTest_periodization hl hv]

/-- Scale the logarithmic term to a unit noise radius. -/
theorem theta_integral_scale (l : ℝ) (hv : 0 < v) :
    1 / (2 * v) * (∫ s in -v..v, log (theta l v s)) =
      1 / 2 * (∫ s in (-1 : ℝ)..1, log (theta (l * v ^ 2) 1 s)) := by
  have hh := intervalIntegral.integral_comp_mul_left
    (a := -1) (b := 1) (fun y => log (theta l v y)) hv.ne'
  simp only [theta_scale, mul_neg, mul_one, smul_eq_mul] at hh
  rw [hh]
  ring

/-- Centering a uniform interval at `x` adds precisely `λ x²` to the
average loss, giving the constant dual objective in `eqn:uniformdual`. -/
theorem uniformLoss_interval (hl : 0 < l) (hv : 0 < v) (x : ℝ) :
    (1 / (2 * v)) * (∫ z in -v..v, uniformLoss l v (x + z)) - l * x ^ 2 =
      l * v ^ 2 / 3 + (1 / 2) * (∫ s in (-1 : ℝ)..1, log (theta (l * v ^ 2) 1 s)) := by
  have hp := ((theta_periodic hl hv).comp log).intervalIntegral_add_eq (x + -v) (-v)
  rw [show x + -v + 2 * v = x + v by ring, show -v + 2 * v = v by ring] at hp
  simp only [Function.comp_apply] at hp
  have hc := (theta_continuous hl hv).log (fun y => (theta_pos hl hv y).ne')
  have ha : Continuous (fun z : ℝ => l * (x + z) ^ 2) := by fun_prop
  have hb : Continuous (fun z : ℝ => log (theta l v (x + z))) :=
    hc.comp (continuous_const.add continuous_id)
  unfold uniformLoss
  rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun z : ℝ => z ^ 2), integral_pow,
    intervalIntegral.integral_comp_add_left (fun z => log (theta l v z)), hp,
    ← theta_integral_scale l hv]
  simp only [Nat.cast_ofNat]
  field_simp
  ring

/-- The loss is the negative logarithm of the normalized lattice mass. -/
theorem uniformLoss_eq_neg_log (hl : 0 < l) (hv : 0 < v) (y : ℝ) :
    uniformLoss l v y = -log (2 * v * uniformTest l v y) := by
  rw [log_mul (mul_pos two_pos hv).ne' (uniformTest_pos hl hv y).ne', uniformTest_log hl hv]
  ring

theorem uniformLoss_nonneg (hl : 0 < l) (hv : 0 < v) (y : ℝ) :
    0 ≤ uniformLoss l v y := by
  have hsum := latticeScore_hasSum hl hv y
  have he := hsum.summable.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
  rw [hsum.tsum_eq] at he
  simpa [latticeScore] using Real.exp_le_exp.mp he

theorem uniformTest_scale (l v y : ℝ) :
    uniformTest l v (v * y) = uniformTest (l * v ^ 2) 1 y / v := by
  rw [uniformTest, theta_scale, uniformTest]
  ring_nf

/-- The derivative in `eqn:Q` is continuous as a function of the residue,
so its integral is finite. -/
theorem logTheta_deriv_continuous (hl : 0 < l) (hv : 0 < v) :
    Continuous (fun s => deriv (fun t => log (theta t v s)) l) := by
  simp only [fun s => ((theta_hasDerivAt hl hv s).log (theta_pos hl hv s).ne').deriv]
  refine Continuous.div ?_ (theta_continuous hl hv) (fun s => (theta_pos hl hv s).ne')
  apply continuous_iff_continuousAt.mpr
  intro y
  let R := |y| + 1
  obtain ⟨u, hu, hub⟩ := theta_majorant (half_pos hl) hv R
  have hc : ContinuousOn (fun s => ∑' k : ℤ,
      -(exp (-l * (s + k • (2 * v)) ^ 2) * (s + k • (2 * v)) ^ 2)) {s | |s| ≤ R} := by
    refine continuousOn_tsum (fun i => ?_) (hu.mul_left (4 / l)) (fun k s hs => ?_)
    · fun_prop
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    refine (theta_deriv_bound hl (show 3 * l / 4 < l by linarith) _).trans ?_
    rw [show k • (2 * v) = 2 * (k : ℝ) * v by rw [zsmul_eq_mul]; ring]
    exact mul_le_mul_of_nonneg_left (hub k s hs) (by positivity)
  exact hc.continuousAt (continuousAt_id.abs.preimage_mem_nhds
    (Iic_mem_nhds (lt_add_one |y|)))

end UnifBest
