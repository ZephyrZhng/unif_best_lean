module

public import UnifBest.Support
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Parameters of the reduced family for Proposition 10

The right logarithmic slope at the end of the plateau identifies the
initial slope parameter with `p`, including when the support is unbounded.
Thus the rate and moment bounds of the general theory apply directly.
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace UnifBest

variable {v t p : ℝ} {f : ℝ → ℝ}

/-- The variance of the conditional excess length in (32). -/
noncomputable def excessVariance (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ r in Ioo (0 : ℝ) 1, excessLength f (1 - t) r ^ 2) - 1

theorem ExponentialTail.on_support (hf : ExponentialTail f t p)
    (z : ℝ) (hz : 1 - t ≤ z) (hz' : 0 < f z) :
    2 * f z = exp (-(p / t) * (z - (1-t))) := by
  rcases hf with ⟨b, _, _, he⟩ | ⟨rfl, he⟩
  · have hh := he z hz
    split at hh
    · exact hh
    · linarith
  · exact he z hz

theorem IsNoise.exponential_slope (h : IsNoise v f) (ht : 0 < t) (ht' : t ≤ 1)
    (hhalf : f 0 = 1 / 2) (hf : ExponentialTail f t p) :
    tailSlope f (1 - t) = p := by
  let a := 1 - t
  have ha : 0 ≤ a := sub_nonneg.mpr ht'
  have hfa := hf.plateau ht hhalf
  have hs : 0 < tail f a := by linarith [h.plateau_mass hhalf ha hfa]
  have hpos := h.pos_of_tail ha hs
  have hid (z : ℝ) (hz : a ≤ z) (hz' : 0 < f z) :
      -log (f z) = log 2 + p / t * (z - a) := by
    have he := congrArg log (hf.on_support z hz hz')
    rw [log_mul (by norm_num) hz'.ne', log_exp] at he
    unfold a at *
    linarith
  have hd : HasDerivWithinAt (fun z => -log (f z)) (p / t) (Ioi a) a := by
    have hd := (((hasDerivAt_id' a).sub_const a).const_mul (p / t)).const_add (log 2)
    rw [mul_one] at hd
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hid a le_rfl hpos)
    filter_upwards [self_mem_nhdsWithin,
      ((h.continuousAt (h.interior_of_tail ha hs)).eventually
        (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds] with z hz hz'
    exact hid z (le_of_lt hz) hz'
  rw [tailSlope, h.plateau_scale hhalf ha hfa, sub_sub_cancel, initialSlope,
    hd.derivWithin (uniqueDiffWithinAt_Ioi a), mul_div_cancel₀ _ ht.ne']

theorem IsNoise.exponential_parameters (h : IsNoise v f) (hv : 0 < v)
    (ht : 0 < t) (ht' : t ≤ 1) (hhalf : f 0 = 1 / 2) (hf : ExponentialTail f t p) :
    let r := tailEntropy f (1 - t)
    let s := excessVariance f t
    0 < r ∧ r ≤ 1 ∧ p ≤ r * (2 - r) ∧ 0 ≤ s ∧ s ≤ (2 : ℝ) ^ r - 1 ∧
    r = p / 2 * (1 + s) ∧ entropy f = log 2 + t * r ∧ 1 ≤ v := by
  have ha := sub_nonneg.mpr ht'
  have ha' := sub_lt_self (1 : ℝ) ht
  have hfa := hf.plateau ht hhalf
  have hs : 0 < tail f (1-t) := by linarith [h.plateau_mass hhalf ha hfa]
  obtain ⟨hr, hr', _, hp⟩ := h.tail_initial ha hs
  rw [h.exponential_slope ht ht' hhalf hf] at hp
  have hr₀ := hr.lt_of_ne fun he => hf.params.1.not_ge (by rw [← he, zero_mul] at hp; exact hp)
  obtain ⟨d, _, hd, _, hd₃, h₂, _⟩ := h.cubic_widths hv ht ht' hhalf hfa
  obtain ⟨h₁, h₂', _⟩ := h.excessLength_moments hhalf ha ha' hfa
  have hrate := h.exponential_rate hhalf ha ha' hfa hf.params.1 hf.params.2
    (by rw [sub_sub_cancel]; exact hf.on_support)
  have he := h.plateau_entropy hhalf ha hfa hs
  rw [sub_sub_cancel] at he
  refine ⟨hr₀, hr', hp, sub_nonneg.mpr h₂, sub_le_sub_right h₂' 1, ?_, he, ?_⟩
  · dsimp only [excessVariance]
    rw [add_sub_cancel]
    exact hrate.1
  · have h₃ : 1 ≤ d^3 := one_le_pow₀ hd
    have hv₂ : 1 ≤ v^2 := by
      rw [h.radius_expansion hhalf ha ha' hfa, h₁, sub_sub_cancel, ← hd₃]
      linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3*(1-t)*t^2 by positivity),
        mul_le_mul_of_nonneg_left h₃ (show 0 ≤ t^3 by positivity)]
    exact (pow_le_pow_iff_left₀ zero_le_one hv.le (by decide : 2 ≠ 0)).mp (by simpa using hv₂)

end UnifBest
