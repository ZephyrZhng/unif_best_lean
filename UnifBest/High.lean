module

public import UnifBest.Widths
public import UnifBest.ExponentialTail
public import UnifBest.Drop
public import UnifBest.Gain
public import UnifBest.Triangle
public import UnifBest.TriangleIntegral
public import UnifBest.UniformChannel

/-!
# Proposition 8 assuming the width and support inequalities

For a noise with a plateau, (44) bounds the fractional gain from matching
the variance. In the high multiplier range this pays for the triangular
error in (45). We isolate exactly the two comparisons from (35) and (39)
that are still needed, including the infinite support case.
-/

public section

open Real MeasureTheory Set

namespace UnifBest

variable {v t p b l d W γ : ℝ} {f : ℝ → ℝ}

/-- The finite support case of (44). -/
theorem truncated_support_gain (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 < b)
    (hp : p = 1 - exp (-b))
    (hf : ∀ z : ℝ, 1 - t ≤ z →
      2 * f z = if z ≤ 1 - t + t * b / p then exp (-(p / t) * (z - (1 - t))) else 0)
    (hd : 1 ≤ d) (heq : d ^ 3 = ∫ r in Ioo (0 : ℝ) 1, excessLength f (1 - t) r ^ 3)
    (hs : 1 ≤ ∫ r in Ioo (0 : ℝ) 1, excessLength f (1 - t) r ^ 2)
    (hW : 0 < W) (hM : W ≤ 1 - t + t * d) :
    t * p ^ 2 * d ^ 2 * max (1 / 6) (d / 7) ≤ 1 - W ^ 3 / (1 - t + t * b / p) ^ 2 := by
  have hp₀ : 0 < p := hp.symm ▸ arrival_prob_pos hb
  have hp₁ : p ≤ 1 := hp.trans_le (sub_le_self _ (exp_pos _).le)
  have hpb : p ≤ b := by linarith [add_one_le_exp (-b)]
  apply support_gain ht ht' hp₀ hp₁ hpb hd hW hM
  have he (n : ℕ) : (∫ r in Ioo (0 : ℝ) 1, excessLength f (1 - t) r ^ n) =
      ∫ r in Ioo (0 : ℝ) 1, truncated b r ^ n := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [excessLength_truncated ht hp₀ hb hp hf hr]
  rw [he 2] at hs
  rw [heq, he 3]
  apply le_trans _ (truncated_drop hb hp)
  exact max_le_max (by linarith only [mul_le_mul_of_nonneg_left hs hp₀.le]) le_rfl

private theorem high_cost {s : Set ℝ}
    (hl : 0 < l) (ht : 0 < t) (ht' : t ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hd : 1 ≤ d) (hd' : d ^ 3 ≤ 6) (hW : 0 < W) (hM : W ≤ 1 - t + t * d)
    (he : W ^ 3 = v ^ 2) (hγ : γ = p / t)
    (hhigh : γ ≤ 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹))
    (htri : let w := γ / (2 * l)
            (∫ z in s, max (γ - 2 * l * z) 0) ^ 2 / 8 ≤
              γ ^ 2 * max (w - (1 - t)) 0 ^ 4 / (32 * w ^ 2)) :
    max 1 (l * v ^ 2) * ((∫ z in s, max (γ - 2 * l * z) 0) ^ 2 / 8) <
      t * p ^ 2 * d ^ 2 * max (1 / 6) (d / 7) / 5 := by
  have hg : 0 < γ := by rw [hγ]; positivity
  have hw : γ / (2 * l) ≤ W := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * l), mul_comm]
    have hc : (v ^ 2) ^ ((3 : ℝ)⁻¹) = W := by
      apply (show Odd 3 by decide).strictMono_pow.injective
      dsimp only
      rw [he]
      simpa using rpow_inv_natCast_pow (sq_nonneg v) (by decide : (3 : ℕ) ≠ 0)
    rwa [hc] at hhigh
  have hu := triangle_lt_gain ht ht' hp hp' hd hd' hW hM (by positivity) hw hγ
  have hi : γ * W ^ 3 / (2 * (γ / (2 * l))) = l * v ^ 2 := by rw [he]; field_simp
  rw [hi] at hu
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_lt hu

private theorem high_compare {cost gain J J' J₀ ρ : ℝ}
    (hc : max 1 ρ * cost < gain / 5)
    (hs : J ≤ J₀ + cost)
    (hw : gain / (5 * max 1 ρ) < J' - J₀) : J < J' := by
  have hM : 0 < max 1 ρ := by positivity
  rw [div_lt_iff₀ (by positivity : 0 < 5 * max 1 ρ)] at hw
  apply lt_of_mul_lt_mul_left _ hM.le
  linarith only [hc, hw, mul_le_mul_of_nonneg_left hs hM.le]

/-- Proposition 8 for a bounded exponential tail, conditional on the
lower bound in (35) and the support bound (39) for this potential. -/
theorem IsNoise.high_finite (h : IsNoise v f) (hv : 0 < v) (hl : 0 < l)
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 < b) (hp : p = 1 - exp (-b))
    (hhalf : f 0 = 1 / 2)
    (hf : ∀ z : ℝ, 1 - t ≤ z →
      2 * f z = if z ≤ 1 - t + t * b / p then exp (-(p / t) * (z - (1 - t))) else 0)
    (hhigh : p / t ≤ 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹))
    (hwidth : let c := 1 - t + t * b / p
              v < c → (1 - v ^ 2 / c ^ 2) / (5 * max 1 (l * v ^ 2)) <
                uniformJ (l * v ^ 2) - uniformJ (l * c ^ 2))
    (hsupport : let c := 1 - t + t * b / p
                penalizedCapacity l (law f) ≤ uniformJ (l * c ^ 2) +
                  (∫ z in Ioc (1 - t) c, max (p / t - 2 * l * z) 0) ^ 2 / 8) :
    penalizedCapacity l (law f) < uniformJ (l * v ^ 2) := by
  have hp₀ : 0 < p := hp.symm ▸ arrival_prob_pos hb
  have hp₁ : p ≤ 1 := hp.trans_le (sub_le_self _ (exp_pos _).le)
  have hfa : f (1 - t) = f 0 := by
    have hh := hf (1 - t) le_rfl
    rw [ite_eq_left (le_add_of_nonneg_right (by positivity)), sub_self, mul_zero, exp_zero] at hh
    linarith
  obtain ⟨d, W, hd, hd', heq, hs, hW, he, hM⟩ := h.cubic_widths hv ht ht' hhalf hfa
  have hgain := truncated_support_gain ht ht' hb hp hf hd heq hs hW hM
  rw [he] at hgain
  have hd₀ := zero_lt_one.trans_le hd
  have ha := sub_nonneg.mpr ht'
  have hc : 0 < 1 - t + t * b / p := by positivity
  have hv' : v < 1 - t + t * b / p := by
    have he' : v ^ 2 / (1 - t + t * b / p) ^ 2 < 1 := by
      exact sub_pos.mp (lt_of_lt_of_le (by positivity) hgain)
    rw [div_lt_one (by positivity)] at he'
    exact lt_of_pow_lt_pow_left₀ 2 hc.le he'
  have hcost := high_cost hl ht ht' hp₀ hp₁ hd hd' hW hM he rfl hhigh
    (triangle_integral_le (a := 1 - t) (c := 1 - t + t * b / p) hl (div_pos hp₀ ht))
  exact high_compare (hcost.trans_le (div_le_div_of_nonneg_right hgain (by norm_num)))
    hsupport (hwidth hv')

/-- Proposition 8 when the support is unbounded. The gain is one. -/
theorem IsNoise.high_infinite (h : IsNoise v f) (hv : 0 < v) (hl : 0 < l)
    (ht : 0 < t) (ht' : t ≤ 1) (hhalf : f 0 = 1 / 2)
    (hfa : f (1 - t) = f 0)
    (hhigh : 1 / t ≤ 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹))
    (hwidth : 1 / (5 * max 1 (l * v ^ 2)) < uniformJ (l * v ^ 2))
    (hsupport : penalizedCapacity l (law f) ≤
      (∫ z in Ioi (1 - t), max (1 / t - 2 * l * z) 0) ^ 2 / 8) :
    penalizedCapacity l (law f) < uniformJ (l * v ^ 2) := by
  obtain ⟨d, W, hd, hd', _, _, hW, he, hM⟩ := h.cubic_widths hv ht ht' hhalf hfa
  have hgain := support_gain_infinite ht ht' hd hd'
  have hcost := high_cost hl ht ht' zero_lt_one le_rfl hd hd' hW hM he rfl hhigh
    (triangle_integral (a := 1 - t) hl (one_div_pos.mpr ht)).le
  exact high_compare (J₀ := 0)
    (hcost.trans_le (div_le_div_of_nonneg_right hgain (by norm_num)))
    (by rwa [zero_add]) (by rwa [sub_zero])

end UnifBest
