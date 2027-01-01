module

public import UnifBest.Flat

/-!
# The two cubic means in the support comparison

Minkowski's bound for the radius follows by expanding the cube and
bounding the first two moments of the excess length by its cubic mean.
-/

public section

open Real MeasureTheory Set

namespace UnifBest

private theorem cubic_mean {T : ℝ → ℝ} (hn : ∀ r, 0 ≤ T r)
    (h₁ : IntegrableOn T (Ioo 0 1))
    (h₂ : IntegrableOn (fun r => T r ^ 2) (Ioo 0 1))
    (h₃ : IntegrableOn (fun r => T r ^ 3) (Ioo 0 1))
    (he : (∫ r in Ioo (0 : ℝ) 1, T r) = 1) :
    ∃ d : ℝ, 1 ≤ d ∧ d ^ 3 = (∫ r in Ioo (0 : ℝ) 1, T r ^ 3) ∧
      1 ≤ (∫ r in Ioo (0 : ℝ) 1, T r ^ 2) ∧ (∫ r in Ioo (0 : ℝ) 1, T r ^ 2) ≤ d ^ 2 := by
  have := level_probability
  have hs := integral_mono (h₁.integrable.const_mul 2)
    (h₂.integrable.fun_add (integrable_const (1 : ℝ))) (fun r => by
      dsimp; linarith only [sq_nonneg (T r - 1)])
  rw [integral_const_mul, he, integral_add h₂.integrable (integrable_const _),
    integral_const, probReal_univ, one_smul] at hs
  have hc := integral_mono (h₁.integrable.const_mul 3)
    (h₃.integrable.fun_add (integrable_const (2 : ℝ))) (fun r => by
      dsimp; linarith only [mul_nonneg (sq_nonneg (T r - 1)) (add_nonneg (hn r) two_pos.le)])
  rw [integral_const_mul, he, integral_add h₃.integrable (integrable_const _),
    integral_const, probReal_univ, one_smul] at hc
  let d := (∫ r in Ioo (0 : ℝ) 1, T r ^ 3) ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have hd : d ^ 3 = ∫ r in Ioo (0 : ℝ) 1, T r ^ 3 :=
    rpow_inv_natCast_pow (by linarith only [hc]) (by decide)
  have hd' : 1 ≤ d := (show Odd 3 by decide).pow_le_pow.mp (by rw [hd]; linarith only [hc])
  refine ⟨d, hd', hd, by linarith only [hs], ?_⟩
  have hpos := zero_lt_one.trans_le hd'
  have h := integral_mono (h₂.integrable.const_mul (3 * d))
    ((h₃.integrable.const_mul 2).fun_add (integrable_const (d ^ 3))) (fun r => by
      dsimp
      linarith only [mul_nonneg (sq_nonneg (T r - d))
        (show 0 ≤ 2 * T r + d from add_nonneg (mul_nonneg two_pos.le (hn r)) hpos.le)])
  rw [integral_const_mul, integral_add (h₃.integrable.const_mul 2) (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_const_mul, ← hd] at h
  apply le_of_mul_le_mul_left _ hpos
  linarith only [h]

/-- The bounds used in (44) and (45), valid for every plateau. The
quantities `W` and `d` are the cubic means of `R` and `T`, respectively. -/
theorem IsNoise.cubic_widths {v t : ℝ} {f : ℝ → ℝ} (h : IsNoise v f)
    (hv : 0 < v) (ht : 0 < t) (ht' : t ≤ 1) (hhalf : f 0 = 1 / 2)
    (hfa : f (1 - t) = f 0) :
    ∃ d W : ℝ, 1 ≤ d ∧ d ^ 3 ≤ 6 ∧
      d ^ 3 = (∫ r in Ioo (0 : ℝ) 1, excessLength f (1 - t) r ^ 3) ∧
      1 ≤ (∫ r in Ioo (0 : ℝ) 1, excessLength f (1 - t) r ^ 2) ∧
      0 < W ∧ W ^ 3 = v ^ 2 ∧ W ≤ 1 - t + t * d := by
  have ha := sub_nonneg.mpr ht'
  have ha' := sub_lt_self (1 : ℝ) ht
  obtain ⟨he, _, h₃⟩ := h.excessLength_moments hhalf ha ha' hfa
  have hi := fun k hk => h.integrable_excessLength_pow hhalf ha ha' hfa (k := k) hk
  obtain ⟨d, hd, heq, hs, hs'⟩ := cubic_mean (T := excessLength f (1 - t))
    (fun _ => ENNReal.toReal_nonneg) (by simpa using hi 0 (by decide))
    (hi 1 (by decide)) (hi 2 (by decide)) he
  let W := (v ^ 2) ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have hW : W ^ 3 = v ^ 2 := rpow_inv_natCast_pow (sq_nonneg _) (by decide)
  refine ⟨d, W, hd, ?_, heq, hs, by unfold W; positivity, hW, ?_⟩
  · have htail : 0 < tail f (1 - t) := by linarith [h.plateau_mass hhalf ha hfa]
    have hu := (h.tail_initial ha htail).2.1
    rw [heq]
    exact h₃.trans ((rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6) hu).trans_eq
      (rpow_one _))
  · apply (show Odd 3 by decide).pow_le_pow.mp
    rw [hW, h.radius_expansion hhalf ha ha' hfa, he, ← heq, sub_sub_cancel]
    have h₁ := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 3 * (1 - t) ^ 2 * t by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hs'
      (show 0 ≤ 3 * (1 - t) * t ^ 2 by positivity)
    linarith only [h₁, h₂]

end UnifBest
