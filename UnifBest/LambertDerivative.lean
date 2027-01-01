module

public import UnifBest.Lambert
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.Deriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating the Lambert series

The geometric bound on the derivatives is summable on any half-line
bounded away from zero. All entries of the double series are nonnegative,
so summing the geometric expansions in the other order gives (38).
-/

public section

open Real Set Filter
open scoped Topology

namespace UnifBest

variable {x y : ℝ}

/-- Contribution of the summand with exponent `-(n + 1)*x` to `-H'(x)`. -/
@[expose] noncomputable def lambertRateTerm (x : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * exp (-((n : ℝ) + 1) * x) / (1 - exp (-((n : ℝ) + 1) * x))

theorem lambertRateTerm_pos (hx : 0 < x) (n : ℕ) : 0 < lambertRateTerm x n :=
  div_pos (mul_pos (by positivity) (exp_pos _)) (sub_pos.mpr (lambert_exp_lt_one hx n))

private theorem weighted_aux {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ (n + 1)) (r / (1 - r) ^ 2) := by
  have h₀ : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h := (hasSum_nat_add_iff' 1).mpr h₀
  simpa using h

private theorem weighted_geometric (hx : 0 < x) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * exp (-((n : ℝ) + 1) * x))
      (exp (-x) / (1 - exp (-x)) ^ 2) := by
  have h : ‖exp (-x)‖ < 1 := by
    rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact neg_lt_zero.mpr hx
  simp only [lambert_exp_pow]
  exact weighted_aux h

private theorem rate_majorant (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    lambertRateTerm y n ≤
      ((n : ℝ) + 1) * exp (-((n : ℝ) + 1) * x) / (1 - exp (-x)) := by
  have hc : 0 < (n : ℝ) + 1 := by positivity
  have hle := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr hc.le))
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hle hc.le)
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))
    (sub_le_sub_left (hle.trans (lambert_exp_le hx n)) _)

theorem lambertRateTerm_summable (hx : 0 < x) : Summable (lambertRateTerm x) :=
  ((weighted_geometric hx).div_const _).summable.of_nonneg_of_le
    (fun n => (lambertRateTerm_pos hx n).le) (rate_majorant hx le_rfl)

theorem lambert_hasDerivAt (hx : 0 < x) :
    HasDerivAt lambert (-(∑' n, lambertRateTerm x n)) x := by
  let g := fun (n : ℕ) (y : ℝ) => -log (1 - exp (-((n : ℝ) + 1) * y))
  let g' := fun (n : ℕ) (y : ℝ) => -lambertRateTerm y n
  have hd (n : ℕ) (y : ℝ) (hy : y ∈ Ioi (x / 2)) : HasDerivAt (g n) (g' n y) y := by
    have he := ((hasDerivAt_id' y).const_mul (-((n : ℝ) + 1))).exp
    have h := ((he.const_sub 1).log
      (sub_pos.mpr (lambert_exp_lt_one ((half_pos hx).trans hy) n)).ne').fun_neg
    convert h using 1
    unfold g' lambertRateTerm
    ring
  have hu := ((weighted_geometric (half_pos hx)).div_const (1 - exp (-(x / 2)))).summable
  have hbd (n : ℕ) (y : ℝ) (hy : y ∈ Ioi (x / 2)) : ‖g' n y‖ ≤
      ((n : ℝ) + 1) * exp (-((n : ℝ) + 1) * (x / 2)) / (1 - exp (-(x / 2))) := by
    dsimp only [g']
    rw [norm_eq_abs, abs_neg, abs_of_pos (lambertRateTerm_pos ((half_pos hx).trans hy) n)]
    exact rate_majorant (half_pos hx) (mem_Ioi.mp hy).le n
  have hm : x ∈ Ioi (x / 2) := half_lt_self hx
  rw [← tsum_neg]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hd hbd hm
    (lambert_summable hx) hm

theorem neg_lambert_deriv (hx : 0 < x) :
    -deriv lambert x = ∑' n, lambertRateTerm x n := by
  rw [(lambert_hasDerivAt hx).deriv, neg_neg]

theorem neg_lambert_deriv_le_exp (hx : 0 < x) :
    -deriv lambert x ≤ exp (-x) / (1 - exp (-x)) ^ 3 := by
  rw [neg_lambert_deriv hx]
  have hr := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  apply le_trans (hasSum_le (rate_majorant hx le_rfl) (lambertRateTerm_summable hx).hasSum
    ((weighted_geometric hx).div_const _))
  exact le_of_eq (by field_simp)

theorem exp_le_neg_lambert_deriv (hx : 0 < x) : exp (-x) ≤ -deriv lambert x := by
  rw [neg_lambert_deriv hx]
  refine le_trans ?_ ((lambertRateTerm_summable hx).le_tsum 0
    (fun n _ => (lambertRateTerm_pos hx n).le))
  simp only [lambertRateTerm, Nat.cast_zero, zero_add, one_mul, neg_mul]
  exact le_div_self (exp_pos _).le (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))
    (sub_le_self _ (exp_pos _).le)

/-- The geometric expansion can be summed row-wise or column-wise. -/
theorem neg_lambert_deriv_sinh (hx : 0 < x) :
    HasSum (fun k : ℕ => 1 / (4 * sinh (((k : ℝ) + 1) * x / 2) ^ 2))
      (-deriv lambert x) := by
  let F := fun n k : ℕ => ((n : ℝ) + 1) * exp (-((n : ℝ) + 1) * (((k : ℝ) + 1) * x))
  have hrow (n : ℕ) : HasSum (F n) (lambertRateTerm x n) := by
    let q := exp (-((n : ℝ) + 1) * x)
    have h : HasSum (fun k : ℕ => ((n : ℝ) + 1) * (q ^ k * q))
        (lambertRateTerm x n) := by
      have hq := hasSum_geometric_of_lt_one (exp_pos _).le (lambert_exp_lt_one hx n)
      convert (hq.mul_right q).mul_left ((n : ℝ) + 1) using 1
      unfold lambertRateTerm q
      rw [div_eq_mul_inv]
      ring
    apply h.congr_fun
    intro k
    dsimp only [F, q]
    rw [← pow_succ, ← exp_natCast_mul, Nat.cast_succ]
    congr 2
    ring
  have hcol (k : ℕ) :
      HasSum (fun n => F n k) (1 / (4 * sinh (((k : ℝ) + 1) * x / 2) ^ 2)) := by
    have hk : 0 < ((k : ℝ) + 1) * x := by positivity
    rw [← exp_div_sq_eq_sinh hk]
    exact weighted_geometric hk
  have hs : Summable (Function.uncurry F) := by
    apply (summable_prod_of_nonneg (by intro p; change 0 ≤ F p.1 p.2; unfold F; positivity)).mpr
    refine ⟨fun n => (hrow n).summable, ?_⟩
    change Summable (fun n => ∑' k, F n k)
    simp only [fun n => (hrow n).tsum_eq]
    exact lambertRateTerm_summable hx
  have h := hs.prod_symm.prod.hasSum
  change HasSum (fun k => ∑' n, F n k) (∑' k, ∑' n, F n k) at h
  rw [hs.tsum_comm] at h
  simp only [fun n => (hrow n).tsum_eq, fun k => (hcol k).tsum_eq] at h
  rw [neg_lambert_deriv hx]
  exact h

/-- The scaled identity (38). -/
theorem lambert_scaled_rate_hasSum (hx : 0 < x) :
    HasSum (fun k : ℕ => (x / (2 * sinh (((k : ℝ) + 1) * x / 2))) ^ 2)
      (x ^ 2 * (-deriv lambert x)) := by
  apply ((neg_lambert_deriv_sinh hx).mul_left (x ^ 2)).congr_fun
  intro k
  rw [div_pow, mul_pow, ← mul_div_assoc, mul_one]
  norm_num

theorem lambert_scaled_rate_le (hx : 0 < x) :
    x ^ 2 * (-deriv lambert x) ≤ π ^ 2 / 6 := by
  have hz : HasSum (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) (π ^ 2 / 6) := by
    simpa [div_pow] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  refine hasSum_le (fun k => ?_) (lambert_scaled_rate_hasSum hx) hz
  have hp : 0 < ((k : ℝ) + 1) * x / 2 := by positivity
  have hs := sinh_pos_iff.mpr hp
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [self_le_sinh_iff.mpr hp.le]

private theorem sinh_scaled (hx : 0 < x) (hxy : x ≤ y) {t : ℝ} (ht : 0 < t) :
    y * sinh (t * x / 2) ≤ x * sinh (t * y / 2) := by
  have hs : ConvexOn ℝ (Ici 0) sinh := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ici 0) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn
    rw [Real.deriv_sinh]
    exact cosh_strictMonoOn.monotoneOn.mono interior_subset
  have hy := hx.trans_le hxy
  have h := hs.2 (show t * y / 2 ∈ Ici 0 from mem_Ici.mpr (by positivity)) (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    (div_pos hx hy).le (sub_nonneg.mpr ((div_le_one hy).mpr hxy)) (by ring)
  simp only [smul_eq_mul, sinh_zero, mul_zero, add_zero,
    show x / y * (t * y / 2) = t * x / 2 by field_simp] at h
  rwa [div_mul_eq_mul_div, le_div_iff₀ hy, mul_comm _ y] at h

/-- Monotonicity after multiplication by the square of the argument. -/
theorem lambert_scaled_rate_antitone :
    AntitoneOn (fun x => x ^ 2 * (-deriv lambert x)) (Ioi 0) := by
  intro x hx y hy hxy
  refine hasSum_le (fun k => ?_) (lambert_scaled_rate_hasSum hy) (lambert_scaled_rate_hasSum hx)
  have hx' := mem_Ioi.mp hx
  have hy' := mem_Ioi.mp hy
  have hsx : 0 < sinh (((k : ℝ) + 1) * x / 2) := sinh_pos_iff.mpr (by positivity)
  have hsy : 0 < sinh (((k : ℝ) + 1) * y / 2) := sinh_pos_iff.mpr (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sinh_scaled hx hxy (show 0 < (k : ℝ) + 1 by positivity)]

end UnifBest
