module

public import UnifBest.Width
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The small-tail estimate for Proposition 10

The two upper bounds for changing width control the width cost and its
product with the variance cost. We bound the two costs separately by
`(25 / 32) * t * r`, then use the product estimate to control their sum.
-/

public section

open Real Set

namespace UnifBest

namespace LowSmall

variable {t r p v l s : ℝ}

private theorem sinh_log_sq {x : ℝ} (hx : 0 < x) :
    sinh (log x / 2) ^ 2 = (x - 1) ^ 2 / (4 * x) := by
  have hs := sqrt_pos.mpr hx
  rw [← log_sqrt hx.le, sinh_log hs]
  field_simp
  rw [sq_sqrt hx.le]
  ring

private theorem power_gap (hr : 0 < r) (hr' : r ≤ 1) :
    ((2 : ℝ) ^ r - 1) ^ 2 / (2 : ℝ) ^ r ≤ r ^ 2 / 2 := by
  have hs : ConvexOn ℝ (Ici 0) sinh := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ici 0) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn
    rw [Real.deriv_sinh]
    exact cosh_strictMonoOn.monotoneOn.mono interior_subset
  have ht := log_pos (show (1 : ℝ) < 2 by norm_num)
  have he := hs.2 (show log 2 / 2 ∈ Ici 0 from (half_pos ht).le)
    (show (0 : ℝ) ∈ Ici 0 from le_rfl) hr.le (sub_nonneg.mpr hr') (by ring)
  simp only [smul_eq_mul, sinh_zero, mul_zero, add_zero, ← mul_div_assoc, ← log_rpow two_pos] at he
  have hp := log_pos (one_lt_rpow (by norm_num : (1 : ℝ) < 2) hr)
  have h := pow_le_pow_left₀ (sinh_pos_iff.mpr (half_pos hp)).le he 2
  rw [mul_pow, sinh_log_sq two_pos, sinh_log_sq (by positivity)] at h
  field_simp at h ⊢
  linarith only [h]

private theorem power_six (hr : 0 < r) (hr' : r ≤ 1) :
    (6 : ℝ) ^ r - 1 ≤ 5 * ((2 : ℝ) ^ r - 1) := by
  have h := (concaveOn_rpow hr.le hr').2 (show (6 : ℝ) ∈ Ici 0 by norm_num)
    (show (1 : ℝ) ∈ Ici 0 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)
  norm_num [smul_eq_mul] at h
  linarith only [h]

private theorem flat_simplify (ht : 0 < t) (ht' : t ≤ 1 / 2) (hr : 0 < r) (hr' : r ≤ 1)
    (hflat : v ^ 2 ≤ 1 + 3 * t ^ 2 * (1 - t) * ((2 : ℝ) ^ r - 1) +
      t ^ 3 * ((6 : ℝ) ^ r - 1)) :
    v ^ 2 ≤ 1 + 4 * t ^ 2 * ((2 : ℝ) ^ r - 1) := by
  have hd := sub_nonneg.mpr (one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hr.le)
  have ht₂ : 0 ≤ 1 - 2 * t := by linarith only [ht']
  linarith only [hflat, mul_le_mul_of_nonneg_left (power_six hr hr') (pow_pos ht 3).le,
    mul_nonneg (mul_nonneg ht₂ (sq_nonneg t)) hd]

private theorem gap_estimate (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hr : 0 < r) (hr' : r ≤ 1) (hv : 1 ≤ v)
    (hflat : v ^ 2 ≤ 1 + 4 * t ^ 2 * ((2 : ℝ) ^ r - 1)) :
    (1 - 1 / v ^ 2) * ((2 : ℝ) ^ r - 1) ≤ r ^ 2 / 2 := by
  have hd := sub_nonneg.mpr (one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hr.le)
  have h4 : 4 * t ^ 2 ≤ 1 := by nlinarith only [ht, ht']
  have hu : v ^ 2 ≤ (2 : ℝ) ^ r := by
    linarith only [hflat, mul_le_mul_of_nonneg_right h4 hd]
  have hv' := zero_lt_one.trans_le hv
  calc
    _ ≤ (1 - 1 / (2 : ℝ) ^ r) * ((2 : ℝ) ^ r - 1) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (one_div_le_one_div_of_le
        (by positivity) hu) _) hd
    _ = ((2 : ℝ) ^ r - 1) ^ 2 / (2 : ℝ) ^ r := by field_simp
    _ ≤ _ := power_gap hr hr'

private theorem width_bounds (hl : 0 < l) (hv : 1 ≤ v) :
    let A := uniformJ l - uniformJ (l * v ^ 2)
    A ≤ (v ^ 2 - 1) / (2 * v) ∧
      l * A ≤ 10 / 48 * (1 - 1 / v ^ 2) := by
  dsimp only
  rcases hv.eq_or_lt with rfl | hv
  · norm_num
  have hv₀ := zero_lt_one.trans hv
  have hv₂ := one_lt_pow₀ hv (show (2 : ℕ) ≠ 0 by decide)
  have hu := (width_change hl (lt_mul_of_one_lt_right hl hv₂)).2
  rw [mul_div_cancel_left₀ _ hl.ne', log_pow] at hu
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hu
  constructor
  · have hs := self_le_sinh_iff.mpr (log_nonneg hv.le)
    rw [sinh_log hv₀] at hs
    push_cast at h₁
    calc
      _ ≤ (v - v⁻¹) / 2 := by linarith only [hs, h₁]
      _ = _ := by field_simp
  · have hπ : π ^ 2 ≤ 10 := by nlinarith only [pi_pos, pi_lt_d2]
    calc
      _ ≤ l * (π ^ 2 / 48 * (1 / l - 1 / (l * v ^ 2))) :=
        mul_le_mul_of_nonneg_left h₂ hl.le
      _ = π ^ 2 / 48 * (1 - 1 / v ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hπ])
        (sub_nonneg.mpr (one_div_le_one_div_of_le one_pos hv₂.le |>.trans_eq (by norm_num)))

private theorem decay (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    24 / 25 ≤ 1 - exp (-2 / t) := by
  have h : 25 ≤ exp 4 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have he : exp (-2 / t) ≤ 1 / 25 := by
    rw [neg_div, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (h.trans (exp_le_exp.mpr
      ((le_div_iff₀ ht).mpr (by linarith only [ht']))))
  linarith only [he]

private theorem width_cost {A d : ℝ} (ht : 0 < t) (hr : 0 < r) (hv : 1 ≤ v)
    (hA : A ≤ (v ^ 2 - 1) / (2 * v)) (hflat : v ^ 2 ≤ 1 + 4 * t ^ 2 * d)
    (hgap : (1 - 1 / v ^ 2) * d ≤ r ^ 2 / 2) : A ≤ 25 / 32 * (t * r) := by
  rcases le_total A 0 with h | h
  · exact h.trans (by positivity)
  have hv₀ := zero_lt_one.trans_le hv
  have hg : 0 ≤ 1 - 1 / v ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith only [hv]
  have hsq : A ^ 2 ≤ (t * r) ^ 2 / 2 := by
    calc
      _ ≤ ((v ^ 2 - 1) / (2 * v)) ^ 2 := pow_le_pow_left₀ h hA _
      _ = (v ^ 2 - 1) / 4 * (1 - 1 / v ^ 2) := by field_simp; ring
      _ ≤ t ^ 2 * d * (1 - 1 / v ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hflat]) hg
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hgap (sq_nonneg t)]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hsq, sq_nonneg (t * r)]

private theorem variance_cost {e : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hr' : r ≤ 1) (hp : 0 < p) (hs : 0 ≤ s) (hs' : s ≤ (2 : ℝ) ^ r - 1)
    (he : r = p / 2 * (1 + s)) (hv : 1 ≤ v) (hl : 0 < l)
    (hlow : 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹) ≤ p / t) (he' : 24 / 25 ≤ e) :
    3 * l * (t ^ 2 * s) / (2 * e) ≤ 25 / 32 * (t * r) := by
  have hs₁ : s ≤ 1 := by
    have h₂ := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr'
    rw [rpow_one] at h₂
    linarith only [hs', h₂]
  have hl' : 2 * l * t ≤ p := by
    rw [← le_div_iff₀ ht]
    exact (le_mul_of_one_le_right (by positivity)
      (one_le_rpow (by nlinarith only [hv] : 1 ≤ v ^ 2) (by norm_num))).trans hlow
  have he₀ : 0 < e := by linarith only [he']
  rw [div_le_iff₀ (by positivity)]
  have hlts : 2 * l * t * s ≤ r :=
    (mul_le_mul_of_nonneg_right hl' hs).trans (by
      linarith only [he, mul_le_mul_of_nonneg_left hs₁ hp.le])
  linarith only [mul_le_mul_of_nonneg_left hlts ht.le,
    mul_le_mul_of_nonneg_left he' (mul_pos ht hr).le]

private theorem product_cost {A e d : ℝ} (hs : 0 ≤ s) (hs' : s ≤ d)
    (hv : 1 ≤ v) (he : 24 / 25 ≤ e)
    (hA : l * A ≤ 10 / 48 * (1 - 1 / v ^ 2))
    (hgap : (1 - 1 / v ^ 2) * d ≤ r ^ 2 / 2) :
    A * (3 * l * (t ^ 2 * s) / (2 * e)) ≤ 125 / 768 * (t * r) ^ 2 := by
  have he₀ : 0 < e := by linarith only [he]
  have hg : 0 ≤ 1 - 1 / v ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith only [hv]
  have h : l * A * s ≤ 10 / 48 * (r ^ 2 / 2) := by
    calc
      _ ≤ 10 / 48 * (1 - 1 / v ^ 2) * s := mul_le_mul_of_nonneg_right hA hs
      _ = 10 / 48 * ((1 - 1 / v ^ 2) * s) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hs' hg).trans hgap) (by norm_num)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),
    mul_le_mul_of_nonneg_left he (sq_nonneg (t * r))]

private theorem combine {A B u : ℝ} (hu : 0 < u) (hA : A ≤ 25 / 32 * u)
    (hB : B ≤ 25 / 32 * u) (hAB : A * B ≤ 125 / 768 * u ^ 2) :
    A + B < u := by
  by_contra! h
  linarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB), hAB,
    mul_le_mul_of_nonneg_left h hu.le, pow_pos hu 2]

end LowSmall

open LowSmall in
/-- The two costs in the peak comparison are strictly less than the noise
entropy increment for `0 < t ≤ 1/2` in the low-multiplier regime. Here
`s` is the variance of the normalized excess length. -/
theorem low_small {t r p v l s : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1 / 2) (hr : 0 < r) (hr' : r ≤ 1) (hp : 0 < p)
    (hs : 0 ≤ s) (hs' : s ≤ (2 : ℝ) ^ r - 1) (he : r = p / 2 * (1 + s))
    (hv : 1 ≤ v) (hl : 0 < l)
    (hflat : v ^ 2 ≤ 1 + 3 * t ^ 2 * (1 - t) * ((2 : ℝ) ^ r - 1) +
      t ^ 3 * ((6 : ℝ) ^ r - 1))
    (hlow : 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹) ≤ p / t) :
    uniformJ l - uniformJ (l * v ^ 2) + 3 * l * (t ^ 2 * s) / (2 * (1 - exp (-2 / t))) <
      t * r := by
  have hf := flat_simplify ht ht' hr hr' hflat
  have hg := gap_estimate ht ht' hr hr' hv hf
  obtain ⟨h₁, h₂⟩ := width_bounds hl hv
  have hd := decay ht ht'
  exact combine (mul_pos ht hr) (width_cost ht hr hv h₁ hf hg)
    (variance_cost ht hr hr' hp hs hs' he hv hl hlow hd) (product_cost hs hs' hv hd h₂ hg)

end UnifBest
