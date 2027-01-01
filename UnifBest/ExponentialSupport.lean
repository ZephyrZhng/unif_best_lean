module

public import UnifBest.High
public import UnifBest.SupportPotential
import UnifBest.SupportInfinite
import Mathlib.Tactic.Linarith

/-!
# Specializing the support potential to exponential tails

We use the same piecewise linear potential as for the infinite support.
The plateau makes no contribution to the excess-slope integral, and
truncation simply changes its upper endpoint.
-/

public section

open Real MeasureTheory Set

namespace UnifBest

variable {l t p b v : ℝ} {f : ℝ → ℝ}

/-- The finite exponential tail in Proposition 8 has an absolutely continuous
potential, and its correction in (39) equals the truncated triangle in (45). -/
theorem IsNoise.exponential_support_finite (h : IsNoise v f) (hl : 0 < l)
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 < b) (hp : p = 1 - exp (-b))
    (hhalf : f 0 = 1 / 2)
    (hf : ∀ z : ℝ, 1 - t ≤ z →
      2 * f z = if z ≤ 1 - t + t * b / p then exp (-(p / t) * (z - (1 - t))) else 0) :
    let c := 1 - t + t * b / p
    ∃ V : ℝ → ℝ, AbsolutelyContinuousOnInterval V 0 c ∧ MonotoneOn V (Icc 0 c) ∧
      (∀ z : ℝ, f z = if |z| ≤ c then (1 / 2) * exp (-V |z|) else 0) ∧
      (∫ z in Ioc 0 c, max (deriv V z - 2 * l * z) 0) =
        ∫ z in Ioc (1 - t) c, max (p / t - 2 * l * z) 0 := by
  let c := 1 - t + t * b / p
  have hp₀ : 0 < p := hp.symm ▸ arrival_prob_pos hb
  have hγ := div_pos hp₀ ht
  have ha := sub_nonneg.mpr ht'
  have hc : 1 - t ≤ c := le_add_of_nonneg_right (by positivity)
  refine ⟨fun z => p / t * max (z - (1 - t)) 0,
    (lipschitz_flat_potential hγ _).lipschitzOnWith.absolutelyContinuousOnInterval,
    ?_, ?_, ?_⟩
  · intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hxy _) le_rfl) hγ.le
  · intro z
    split
    · rename_i hz
      dsimp only
      rw [← h.abs_eq z]
      rcases le_total (1 - t) |z| with hle | hle
      · rw [max_eq_left (sub_nonneg.mpr hle), ← neg_mul,
          ← (hf _ hle).trans (ite_eq_left hz)]
        ring
      · have he := hf (1 - t) le_rfl
        rw [ite_eq_left hc, sub_self, mul_zero, exp_zero] at he
        rw [max_eq_right (sub_nonpos.mpr hle), mul_zero, neg_zero, exp_zero]
        linarith only [h.antitoneOn (abs_nonneg z) ha hle, h.le_zero |z|, hhalf, he]
    · rename_i hz
      have he := hf |z| (hc.trans (le_of_not_ge hz))
      rw [ite_eq_right hz, h.abs_eq z] at he
      linarith only [he]
  · rw [integral_flat_potential hl measurableSet_Ioc (fun _ hx => hx.1.le),
      Ioc_inter_Ioi, max_eq_right ha]

end UnifBest
