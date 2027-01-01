module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The triangle cost in Proposition 8

The fourth power in (45) controls both the cost itself and its product
with the width parameter. The two estimates are compared separately with
the two terms in the gain bound (44).
-/

public section

namespace UnifBest

variable {t p d W w γ : ℝ}

/-- Exact comparison of the constants, using `35³ · 6 < 64³`. -/
theorem thirty_five_mul_lt_sixty_four (hd : d ^ 3 ≤ 6) : 35 * d < 64 := by
  by_contra! h
  have h₀ : (64 : ℝ) / 35 ≤ d := by linarith only [h]
  have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64 / 35) h₀ 3
  linarith only [hc, hd]

/-- The positive part allows the triangle to disappear inside the plateau.
The first bound is `(w - a)₊ / w ≤ √t` with denominators cleared. The second
bound controls the additional factor `W³ / w`. -/
private theorem triangle_geometry (ht : 0 < t) (ht' : t ≤ 1) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (hW' : 0 < W) (hW : W ≤ 1 - t + t * d) (hw : 0 < w) (hw' : w ≤ W) :
    max (w - (1 - t)) 0 ^ 4 ≤ t * w ^ 2 * (t * d) ^ 2 ∧
    W ^ 3 * max (w - (1 - t)) 0 ^ 4 ≤ w ^ 3 * (t * d) ^ 4 := by
  let A := 1 - t + t * d
  let r := max (w - (1 - t)) 0
  have hA : w ≤ A := hw'.trans hW
  have hA' := hw.trans_le hA
  have hr : 0 ≤ r := le_max_right _ _
  have hd₀ := zero_lt_one.trans_le hd
  have ha := sub_nonneg.mpr ht'
  have hr' : r ≤ t * d := max_le (by unfold A at hA; linarith only [hA]) (by positivity)
  have hcross : r * A ≤ w * (t * d) := by
    unfold r
    rw [max_mul_of_nonneg _ _ hA'.le, zero_mul]
    refine max_le ?_ (by positivity)
    have h := mul_nonneg ha (sub_nonneg.mpr hA)
    unfold A at h ⊢
    linarith only [h]
  have hs : (t * d) ^ 2 ≤ t * A ^ 2 := by
    have hx : 0 ≤ 1 - t + t * d * (2 - d) :=
      add_nonneg ha (mul_nonneg (by positivity) (sub_nonneg.mpr hd'))
    unfold A
    linarith only [mul_nonneg (mul_nonneg ht.le ha) hx]
  have hsq : r ^ 2 ≤ t * w ^ 2 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hA' 2)).mp
    calc
      _ = (r * A) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ (w * (t * d)) ^ 2 := pow_le_pow_left₀ (by positivity) hcross _
      _ ≤ w ^ 2 * (t * A ^ 2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = _ := by ring
  constructor
  · calc
      _ = r ^ 2 * r ^ 2 := by change r ^ 4 = _; ring
      _ ≤ _ := mul_le_mul hsq (pow_le_pow_left₀ hr hr' 2) (sq_nonneg _) (by positivity)
  · have h := (mul_le_mul_of_nonneg_left hW hr).trans hcross
    calc
      _ = (r * W) ^ 3 * r := by change W ^ 3 * r ^ 4 = _; ring
      _ ≤ (w * (t * d)) ^ 3 * (t * d) :=
        mul_le_mul (pow_le_pow_left₀ (mul_nonneg hr hW'.le) h 3) hr' hr (by positivity)
      _ = _ := by ring

/-- The strict cost comparison following (45) in Proposition 8. Here
`W = ‖R‖₃`, `d = ‖T‖₃`, and `w = γ / (2 * λ)`. -/
theorem triangle_lt_gain (ht : 0 < t) (ht' : t ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hd : 1 ≤ d) (hd' : d ^ 3 ≤ 6) (hW : 0 < W) (hW' : W ≤ 1 - t + t * d)
    (hw : 0 < w) (hw' : w ≤ W) (hγ : γ = p / t) :
    max 1 (γ * W ^ 3 / (2 * w)) * (γ ^ 2 * max (w - (1 - t)) 0 ^ 4 / (32 * w ^ 2)) <
      t * p ^ 2 * d ^ 2 * max (1 / 6) (d / 7) / 5 := by
  subst γ
  have hd₀ := zero_lt_one.trans_le hd
  have hd₁ := thirty_five_mul_lt_sixty_four hd'
  obtain ⟨h₁, h₂⟩ := triangle_geometry ht ht' hd (by linarith only [hd₁]) hW hW' hw hw'
  rw [max_mul_of_nonneg _ _ (by positivity), one_mul, max_lt_iff]
  constructor
  · calc
      _ ≤ (p / t) ^ 2 * (t * w ^ 2 * (t * d) ^ 2) / (32 * w ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) (by positivity)
      _ = t * p ^ 2 * d ^ 2 / 32 := by field_simp
      _ < t * p ^ 2 * d ^ 2 * (1 / 6) / 5 := by
        linarith only [show 0 < t * p ^ 2 * d ^ 2 by positivity]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
  · calc
      _ = (p / t) ^ 3 * (W ^ 3 * max (w - (1 - t)) 0 ^ 4) / (64 * w ^ 3) := by ring
      _ ≤ (p / t) ^ 3 * (w ^ 3 * (t * d) ^ 4) / (64 * w ^ 3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity)
      _ = t * p ^ 2 * d ^ 3 * (p * d) / 64 := by field_simp
      _ < t * p ^ 2 * d ^ 2 * (d / 7) / 5 := by
        have h : 35 * (p * d) < 64 := by
          linarith only [hd₁, mul_le_mul_of_nonneg_right hp' hd₀.le]
        linarith only [mul_lt_mul_of_pos_left h (show 0 < t * p ^ 2 * d ^ 3 by positivity)]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)

end UnifBest
