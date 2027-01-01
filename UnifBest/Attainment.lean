module

public import UnifBest.Theta
public import UnifBest.CdfOutput
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Attaining the uniform test output

The input cdf from Zhang's uniform-channel construction is the left half
of a lattice Gaussian sum divided by the full sum. We compare the two
halves at distinct arguments to prove monotonicity without differentiating.
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace UnifBest

/-- Unnormalized mass on the left half lattice, relative to the point `x`. -/
def halfTheta (l v x : ℝ) : ℝ :=
  ∑' n : ℕ, exp (-l * (x - (2 * (n : ℝ) + 1) * v) ^ 2)

/-- The uniform channel input cumulative distribution function. -/
def uniformInputCDF (l v x : ℝ) : ℝ := halfTheta l v x / theta l v (x - v)

variable {l v : ℝ}

theorem halfTheta_summable (hl : 0 < l) (hv : 0 < v) (x : ℝ) :
    Summable (fun n : ℕ => exp (-l * (x - (2 * (n : ℝ) + 1) * v) ^ 2)) := by
  have h := (summable_int_iff_summable_nat_and_neg.mp (theta_summable hl hv (v - x))).1
  apply h.congr
  intro n
  simp only [Int.cast_natCast]
  ring_nf

theorem theta_eq_halfTheta_add (hl : 0 < l) (hv : 0 < v) (x : ℝ) :
    theta l v (x - v) = halfTheta l v x + halfTheta l v (-x) := by
  rw [← theta_even l v (x - v), neg_sub, theta,
    ← tsum_nat_add_neg_add_one (theta_summable hl hv (v - x)),
    halfTheta, halfTheta, ← (halfTheta_summable hl hv x).tsum_add (halfTheta_summable hl hv (-x))]
  apply tsum_congr
  intro n
  simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
  ring_nf

theorem halfTheta_continuous (hl : 0 < l) (hv : 0 < v) : Continuous (halfTheta l v) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let R := |x| + 1
  have hu := (halfTheta_summable (half_pos hl) hv 0).mul_left (exp (l * R ^ 2))
  have hc : ContinuousOn (halfTheta l v) {y | |y| ≤ R} := by
    refine continuousOn_tsum (fun n => ?_) hu ?_
    · fun_prop
    intro n y hy
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
    have h : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (le_trans hy (le_abs_self R))
    generalize (2 * (n : ℝ) + 1) * v = z
    linarith only [mul_le_mul_of_nonneg_left h hl.le, mul_nonneg hl.le (sq_nonneg (2 * y - z))]
  exact hc.continuousAt (continuousAt_id.abs.preimage_mem_nhds
    (Iic_mem_nhds (lt_add_one |x|)))

theorem uniformInputCDF_continuous (hl : 0 < l) (hv : 0 < v) :
    Continuous (uniformInputCDF l v) :=
  (halfTheta_continuous hl hv).div
    ((theta_continuous hl hv).comp (continuous_id.sub continuous_const))
    (fun x => (theta_pos hl hv (x - v)).ne')

theorem uniformInputCDF_symm (hl : 0 < l) (hv : 0 < v) (x : ℝ) :
    uniformInputCDF l v x + uniformInputCDF l v (-x) = 1 := by
  have hp := theta_pos hl hv (x - v)
  rw [uniformInputCDF, uniformInputCDF, theta_eq_halfTheta_add hl hv (-x), neg_neg, add_comm
    (halfTheta l v (-x)), ← theta_eq_halfTheta_add hl hv x, ← add_div,
    ← theta_eq_halfTheta_add hl hv x, div_self hp.ne']

/-- The expression `eqn:Flambda` in Zhang's uniform-channel paper.
Periodicity lets us use a common normalizing constant. -/
theorem uniformInputCDF_eq_sum (hl : 0 < l) (hv : 0 < v) (x : ℝ) :
    uniformInputCDF l v x =
      2 * v * ∑' j : ℕ, uniformTest l v (x - v - 2 * (j : ℝ) * v) := by
  rw [uniformInputCDF, halfTheta, ← tsum_div_const, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have he : theta l v (x - v - 2 * (j : ℝ) * v) = theta l v (x - v) := by
    rw [show 2 * (j : ℝ) * v = (j : ℤ) • (2 * v) by
      rw [zsmul_eq_mul, Int.cast_natCast]; ring]
    exact (theta_periodic hl hv).sub_zsmul_eq _
  rw [uniformTest, he, show x - v - 2 * (j : ℝ) * v = x - (2 * (j : ℝ) + 1) * v by ring]
  have := theta_pos hl hv (x - v)
  field_simp

/-- Translating the argument by one period cancels all but the first
term of the half-lattice sum. -/
theorem halfTheta_difference (hl : 0 < l) (hv : 0 < v) (y : ℝ) :
    halfTheta l v (y + v) = exp (-l * y ^ 2) + halfTheta l v (y - v) := by
  rw [halfTheta, (halfTheta_summable hl hv _).tsum_eq_zero_add, halfTheta]
  congr 1
  · simp
  · apply tsum_congr
    intro n
    push_cast
    ring_nf

theorem uniformInputCDF_difference (hl : 0 < l) (hv : 0 < v) (y : ℝ) :
    uniformInputCDF l v (y + v) - uniformInputCDF l v (y - v) = 2 * v * uniformTest l v y := by
  have he : theta l v (y - v - v) = theta l v y := by
    rw [← (theta_periodic hl hv) (y - v - v), show y - v - v + 2 * v = y by ring]
  rw [uniformInputCDF, uniformInputCDF, add_sub_cancel_right, he, ← sub_div,
    halfTheta_difference hl hv, add_sub_cancel_right, uniformTest]
  have := theta_pos hl hv y
  field_simp

/-- Comparing the two sides of the lattice pairwise gives the same sign as
the double sum in the derivative of Zhang's input cdf. -/
private theorem halfTheta_cross {x y : ℝ} (hl : 0 < l) (hv : 0 < v) (hxy : x < y) :
    halfTheta l v x * halfTheta l v (-y) < halfTheta l v y * halfTheta l v (-x) := by
  let w (n : ℕ) (t : ℝ) := exp (-l * (t - (2 * (n : ℝ) + 1) * v) ^ 2)
  have hp (n j : ℕ) : w n x * w j (-y) < w n y * w j (-x) := by
    unfold w
    rw [← exp_add, ← exp_add, exp_lt_exp]
    have ht : 0 < 4 * l * v * ((n : ℝ) + j + 1) * (y - x) := by
      have := sub_pos.mpr hxy
      positivity
    linarith only [ht]
  have hi (n : ℕ) : w n x * halfTheta l v (-y) < w n y * halfTheta l v (-x) := by
    rw [halfTheta, halfTheta, ← tsum_mul_left, ← tsum_mul_left]
    exact ((halfTheta_summable hl hv (-y)).mul_left (w n x)).tsum_lt_tsum
      (fun j => (hp n j).le) (hp n 0) ((halfTheta_summable hl hv (-x)).mul_left (w n y))
  unfold halfTheta
  rw [← tsum_mul_right, ← tsum_mul_right]
  exact ((halfTheta_summable hl hv x).mul_right _).tsum_lt_tsum
    (fun n => (hi n).le) (hi 0) ((halfTheta_summable hl hv y).mul_right _)

theorem uniformInputCDF_strictMono (hl : 0 < l) (hv : 0 < v) : StrictMono (uniformInputCDF l v) := by
  intro x y hxy
  rw [uniformInputCDF, uniformInputCDF,
    div_lt_div_iff₀ (theta_pos hl hv _) (theta_pos hl hv _),
    theta_eq_halfTheta_add hl hv, theta_eq_halfTheta_add hl hv]
  linarith only [halfTheta_cross hl hv hxy]

/-- On a lattice tending left, the numerator is the tail of a fixed
convergent series, and the denominator is constant. -/
private theorem uniformInputCDF_limit_seq (hl : 0 < l) (hv : 0 < v) :
    Tendsto (fun n : ℕ => uniformInputCDF l v (v - (n : ℤ) • (2 * v))) atTop (𝓝 0) := by
  have ht := (tendsto_sum_nat_add (fun k : ℕ => exp (-l * (2 * (k : ℝ) * v) ^ 2))).div_const
    (theta l v 0)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards with n
  rw [uniformInputCDF, show v - (n : ℤ) • (2 * v) - v = 0 - (n : ℤ) • (2 * v) by ring,
    (theta_periodic hl hv).sub_zsmul_eq, halfTheta]
  congr 1
  apply tsum_congr
  intro k
  rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_add]
  ring_nf

theorem uniformInputCDF_atBot (hl : 0 < l) (hv : 0 < v) :
    Tendsto (uniformInputCDF l v) atBot (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    refine Eventually.of_forall fun x => ha.trans_le ?_
    exact div_nonneg (tsum_nonneg fun _ => (exp_pos _).le) (theta_pos hl hv _).le
  · intro a ha
    obtain ⟨n, hn⟩ := ((uniformInputCDF_limit_seq hl hv).eventually (gt_mem_nhds ha)).exists
    exact (eventually_le_atBot (v - (n : ℤ) • (2 * v))).mono fun y hy =>
      ((uniformInputCDF_strictMono hl hv).monotone hy).trans_lt hn

theorem uniformInputCDF_atTop (hl : 0 < l) (hv : 0 < v) :
    Tendsto (uniformInputCDF l v) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((uniformInputCDF_atBot hl hv).comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with x
  simp only [Function.comp_apply]
  linarith [uniformInputCDF_symm hl hv x]

/-- The uniform channel admits an input with the periodized-Gaussian
test density as its exact output density. -/
theorem uniform_output_attained (hl : 0 < l) (hv : 0 < v) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      outputLaw μ (uniformLaw v) = law (uniformTest l v) :=
  exists_input_of_cdf hv (uniformInputCDF_strictMono hl hv).monotone
    (uniformInputCDF_continuous hl hv) (uniformInputCDF_atBot hl hv)
    (uniformInputCDF_atTop hl hv) (uniformInputCDF_difference hl hv)

end UnifBest
