module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Support gain in Proposition 8

Equation `eqn:gain` is a scalar consequence of Minkowski's bound on the two
third-moment norms and the estimates in `eqn:drop`.
-/

public section

namespace UnifBest

/-- Convexity of the cube with weights proportional to the two portions of
the support, `a` and `B`. -/
private theorem cube_ratio {a B x : ℝ} (ha : 0 ≤ a) (hB : 0 < B) (hx : 0 ≤ x) :
    (a + B * x) ^ 3 / (a + B) ^ 2 ≤ a + B * x ^ 3 := by
  have hc : 0 < a + B := by positivity
  have hw : a / (a + B) + B / (a + B) = 1 := by
    rw [← add_div, div_self hc.ne']
  have h := (convexOn_pow (𝕜 := ℝ) 3).2 (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr hx)
    (div_nonneg ha hc.le) (div_nonneg hB.le hc.le) hw
  simp only [smul_eq_mul, mul_one, one_pow, div_mul_eq_mul_div, ← add_div, div_pow] at h
  field_simp at h ⊢
  exact h

/-- The larger of the two estimates in `eqn:drop` controls the desired
factor. For small `d`, use `(7/6)² / 6 ≤ 1/4`. For large `d` the second term
is already exact. -/
private theorem gain_factor {p d : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hd : 1 ≤ d) :
    p ^ 2 * d ^ 2 * max (1 / 6) (d / 7) ≤ max (p / 4) (p ^ 2 * d ^ 3 / 7) := by
  have hd' := zero_lt_one.trans_le hd
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · rcases le_total d (7 / 6) with h | h
    · apply le_max_of_le_left
      have hp₂ : p ^ 2 ≤ p := by nlinarith
      have h₂ := pow_le_pow_left₀ hd'.le h 2
      linarith [mul_le_mul hp₂ h₂ (sq_nonneg d) hp.le]
    · apply le_max_of_le_right
      have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ p ^ 2 * d ^ 2 by positivity)
      linarith only [hs]
  · exact le_max_of_le_right (le_of_eq (by ring))

/-- The gain in Proposition 8 for a finite support radius. Here `d = ‖T‖₃`
and `W = ‖R‖₃`. The hypotheses are Minkowski's bound and Lemma 7. -/
theorem support_gain {t p b d W : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1) (hb : p ≤ b) (hd : 1 ≤ d)
    (hW : 0 < W) (hM : W ≤ 1 - t + t * d)
    (hdrop : max (p / 4) (p ^ 2 * d ^ 3 / 7) ≤ 1 - p ^ 2 * d ^ 3 / b ^ 2) :
    t * p ^ 2 * d ^ 2 * max (1 / 6) (d / 7) ≤
      1 - W ^ 3 / (1 - t + t * b / p) ^ 2 := by
  have hb' := hp.trans_le hb
  have hd' := zero_lt_one.trans_le hd
  have hc := cube_ratio (sub_nonneg.mpr ht') (show 0 < t * b / p by positivity)
    (show 0 ≤ p * d / b by positivity)
  rw [show t * b / p * (p * d / b) = t * d by field_simp,
    show t * b / p * (p * d / b) ^ 3 = t * (p ^ 2 * d ^ 3 / b ^ 2) by field_simp] at hc
  have hw := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hW.le hM 3)
    (sq_nonneg (1 - t + t * b / p))).trans hc
  linarith only [hw, mul_le_mul_of_nonneg_left ((gain_factor hp hp' hd).trans hdrop) ht.le]

/-- At infinite support, `p = 1`, and the upper bound on the third moment
suffices without taking a limit in the support radius. -/
theorem support_gain_infinite {t d : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hd : 1 ≤ d)
    (hd' : d ^ 3 ≤ 6) :
    t * (1 : ℝ) ^ 2 * d ^ 2 * max (1 / 6) (d / 7) ≤ 1 := by
  have hm : max ((1 : ℝ) / 4) (1 ^ 2 * d ^ 3 / 7) ≤ 1 :=
    max_le (by norm_num) (by linarith)
  have h := mul_le_mul_of_nonneg_left ((gain_factor one_pos le_rfl hd).trans hm) ht.le
  linarith only [h, ht']

end UnifBest
