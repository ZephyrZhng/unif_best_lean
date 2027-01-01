module

public import UnifBest.Width
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 10 for tails of mass at least one half

The entropy surplus exceeds `r / 10`. In the low multiplier range we bound
the uniform-channel loss by estimating the first exponential parameter of
the Lambert series. We use a polynomial form of the width estimate.
-/

public section

open Real Set

namespace UnifBest

variable {t r p v l : ℝ}

private theorem large_log_bound (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) :
    1 / 10 < t - log (1 + 3 * t ^ 2 + 2 * t ^ 3) / 2 := by
  let F (x : ℝ) := x - log (1 + 3 * x ^ 2 + 2 * x ^ 3) / 2
  have hd (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 1) : HasDerivAt F
      (1 - (6 * x + 6 * x ^ 2) / (1 + 3 * x ^ 2 + 2 * x ^ 3) / 2) x := by
    have hx' : 0 < x := by linarith only [hx.1]
    have hd' : HasDerivAt (fun x : ℝ => 1 + 3 * x ^ 2 + 2 * x ^ 3)
        (6 * x + 6 * x ^ 2) x := by
      convert (((hasDerivAt_pow 2 x).const_mul 3).const_add 1).add
        ((hasDerivAt_pow 3 x).const_mul 2) using 1
      norm_num
      ring
    exact (hasDerivAt_id' x).sub ((hd'.log (by positivity)).div_const 2)
  have hm : AntitoneOn F (Icc (1 / 2) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have h := interior_subset hx
    have hx' : 0 < x := by linarith only [h.1]
    rw [(hd x h).deriv]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2)
      (show 0 ≤ 2 * x ^ 2 + 2 * x - 1 by nlinarith only [sq_nonneg x, h.1])]
  refine lt_of_lt_of_le ?_ (hm (show t ∈ Icc (1 / 2) 1 from ⟨ht, ht'⟩)
    (show (1 : ℝ) ∈ Icc (1 / 2) 1 by norm_num) ht')
  have h6 : log 6 < 9 / 5 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_lt_d9, log_three_lt_d9]
  norm_num [F]
  linarith only [h6]

theorem low_large_entropy (ht : 1 / 2 ≤ t) (ht' : t ≤ 1)
    (hr : 0 < r) (hv : 0 < v)
    (hflat : v ^ 2 ≤ (1 + 3 * t ^ 2 + 2 * t ^ 3) ^ r) :
    r / 10 < t * r - log v := by
  have ht₀ : 0 < t := by linarith
  have h := log_le_log (sq_pos_of_pos hv) hflat
  rw [log_rpow (by positivity), log_pow] at h
  norm_num at h
  linarith only [h, mul_lt_mul_of_pos_right (large_log_bound ht ht') hr]

/-- Dividing the width polynomial by the cube of the square root of the
tail mass gives a convex function. It suffices to check the endpoints. -/
private theorem large_poly (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) :
    (1 + 3 * t ^ 2 + 2 * t ^ 3) ^ 2 ≤ 36 * t ^ 3 := by
  let F (x : ℝ) := (x ^ 3)⁻¹ + 3 * x + 2 * x ^ 3
  have hc : ConvexOn ℝ (Ioi 0) F := by
    have hn : ConvexOn ℝ (Ioi 0) (fun x : ℝ => (x ^ 3)⁻¹) := by
      simpa only [zpow_neg, zpow_ofNat] using (convexOn_zpow (𝕜 := ℝ) (-3))
    have hp := (convexOn_pow (𝕜 := ℝ) 3).subset Ioi_subset_Ici_self (convex_Ioi _)
    exact (hn.add ((convexOn_id (convex_Ioi _)).smul (by norm_num : (0 : ℝ) ≤ 3))).add
      (hp.smul (by norm_num : (0 : ℝ) ≤ 2))
  let a := √(1 / 2 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have ha₂ : a ^ 2 = 1 / 2 := sq_sqrt (by norm_num)
  have haF : F a ≤ 6 := by
    have hi : (a ^ 3)⁻¹ = 4 * a := by
      field_simp
      nlinarith only [congrArg (fun z : ℝ => z ^ 2) ha₂]
    unfold F
    rw [hi, pow_succ, ha₂]
    nlinarith only [ha₂]
  have ht₀ : 0 < t := by linarith
  let x := √t
  have hx : 0 < x := sqrt_pos.mpr ht₀
  have hx₂ : x ^ 2 = t := sq_sqrt ht₀.le
  have hmem : x ∈ Icc a 1 := ⟨sqrt_le_sqrt ht, by nlinarith only [hx₂, ht']⟩
  have hF : F x ≤ 6 := (hc.le_max_of_mem_Icc ha zero_lt_one hmem).trans
    (max_le haF (by norm_num [F]))
  have h : 1 + 3 * t ^ 2 + 2 * t ^ 3 ≤ 6 * x ^ 3 := by
    calc
      _ = F x * x ^ 3 := by
        unfold F
        rw [← hx₂, add_mul, add_mul, inv_mul_cancel₀ (by positivity : x ^ 3 ≠ 0)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hF (by positivity)
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [← hx₂]
  ring

private theorem large_rho (ht : 1 / 2 ≤ t) (ht' : t ≤ 1)
    (hr' : r ≤ 1) (hp : 0 < p)
    (hflat : v ^ 2 ≤ (1 + 3 * t ^ 2 + 2 * t ^ 3) ^ r)
    (hlow : 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹) ≤ p / t) :
    l * v ^ 2 ≤ 5 / 3 * p := by
  have ht₀ : 0 < t := by linarith
  let W := (v ^ 2) ^ ((3 : ℝ)⁻¹)
  have hW : W ^ 3 = v ^ 2 := by
    simpa [W] using rpow_inv_natCast_pow (sq_nonneg v) (by decide : (3 : ℕ) ≠ 0)
  have hv : v ^ 2 ≤ 1 + 3 * t ^ 2 + 2 * t ^ 3 := by
    exact hflat.trans (rpow_le_self_of_one_le
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
      hr')
  have hW' : W ^ 2 ≤ 10 / 3 * t := by
    apply (pow_le_pow_iff_left₀ (sq_nonneg W) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, hW]
    refine ((pow_le_pow_left₀ (sq_nonneg _) hv 2).trans (large_poly ht ht')).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  calc
    l * v ^ 2 = (2 * l * W) * (W ^ 2) / 2 := by rw [← hW]; ring
    _ ≤ (p / t) * (10 / 3 * t) / 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul hlow hW' (sq_nonneg W) (by positivity))
        (by norm_num)
    _ = 5 / 3 * p := by field_simp; norm_num

private theorem four_lt_exp : 4 < exp (7 / 5) := by
  apply (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 4) (exp_pos _).le
    (by decide : (5 : ℕ) ≠ 0)).mp
  have h := pow_lt_pow_left₀ (show 2.7 < exp 1 by linarith only [exp_one_gt_d9])
    (by norm_num) (by decide : (7 : ℕ) ≠ 0)
  rw [← exp_natCast_mul] at h ⊢
  norm_num at h ⊢
  linarith only [h]

private theorem large_exp {ρ : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (hp' : p ≤ 1)
    (hle : ρ ≤ 5 / 3 * p) : exp (-(π ^ 2 / (2 * ρ))) ≤ p ^ 2 / 16 := by
  have hl : 7 / 5 / p ≤ π ^ 2 / (4 * ρ) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    have hπ : 49 / 5 ≤ π ^ 2 := by nlinarith only [pi_gt_d2]
    linarith only [mul_le_mul_of_nonneg_right hπ hp.le, hle, hp]
  have he : 4 / p ≤ exp (π ^ 2 / (4 * ρ)) := by
    have h : 1 / p ≤ exp (π ^ 2 / (4 * ρ) - 7 / 5) := by
      apply le_trans _ (add_one_le_exp _)
      have hh : 1 / p ≤ 7 / 5 / p - 7 / 5 + 1 := by field_simp; linarith
      linarith only [hh, hl]
    rw [show 4 / p = 4 * (1 / p) by ring]
    apply le_trans (mul_le_mul four_lt_exp.le h (by positivity) (exp_pos _).le)
    rw [← exp_add, add_comm, sub_add_cancel]
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (π ^ 2 / (4 * ρ)) = π ^ 2 / (2 * ρ)
    by norm_num; ring] at hs
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
  exact le_of_eq (by field_simp; norm_num)

private theorem large_rate (hr : 0 < r) (hr' : r ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1) (hs : p ≤ r * (2 - r)) : p ^ 2 ≤ 5 / 4 * r := by
  have h : p * (2 - r) ≤ 5 / 4 := by
    nlinarith only [hs, sq_nonneg (r - 1 / 2),
      mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hr')]
  linarith only [mul_le_mul_of_nonneg_right hs hp.le, mul_le_mul_of_nonneg_right h hr.le]

private theorem large_loss {ρ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hr' : r ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1) (hs : p ≤ r * (2 - r))
    (hle : ρ ≤ 5 / 3 * p) :
    gaussianTerm ρ - uniformJ ρ ≤ r / 10 := by
  rw [uniformJ_eq_gaussianTerm_sub_lambert hρ, sub_sub_cancel]
  have he := large_exp hρ hp hp' hle
  have hd : 15 / 16 ≤ 1 - exp (-(π ^ 2 / (2 * ρ))) := by
    linarith only [he, pow_le_pow_left₀ hp.le hp' 2]
  apply (lambert_le_exp (by positivity : 0 < π ^ 2 / (2 * ρ))).trans
  apply le_trans (div_le_div₀ (by positivity) he (by norm_num : (0 : ℝ) < (15 / 16) ^ 2)
    (pow_le_pow_left₀ (by norm_num) hd 2))
  norm_num
  linarith only [large_rate hr hr' hp hp' hs, hr]

/-- Proposition 10, the scalar comparison in the regime `1/2 ≤ t`. -/
theorem low_large (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1) (hs : p ≤ r * (2 - r)) (hv : 0 < v) (hl : 0 < l)
    (hflat : v ^ 2 ≤ (1 + 3 * t ^ 2 + 2 * t ^ 3) ^ r)
    (hlow : 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹) ≤ p / t) :
    gaussianTerm (l * v ^ 2) - uniformJ (l * v ^ 2) < t * r - log v :=
  (large_loss (by positivity : 0 < l * v ^ 2) hr hr' hp hp' hs
    (large_rho ht ht' hr' hp hflat hlow)).trans_lt (low_large_entropy ht ht' hr hv hflat)

end UnifBest
