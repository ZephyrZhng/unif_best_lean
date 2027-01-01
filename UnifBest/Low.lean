module

public import UnifBest.LowLarge
public import UnifBest.LowSmall
public import UnifBest.TailParameters

/-!
# Low multiplier comparison

For a tail of mass at least one half the entropy gap already dominates
the Gaussian residue loss. For smaller mass we use the peak estimate (47).
-/

public section
open Real MeasureTheory
namespace UnifBest.IsNoise

variable {f : ℝ → ℝ} {v t p l : ℝ} (h : IsNoise v f)
include h

/-- Equation (50) and the case of Proposition 10 with a short plateau. -/
theorem low_large_tail (hv : 0 < v) (hl : 0 < l) (ht : 1 / 2 ≤ t) (ht' : t ≤ 1)
    (hhalf : f 0 = 1 / 2) (hf : ExponentialTail f t p)
    (hlow : 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹) ≤ p / t) :
    penalizedCapacity l (law f) < uniformJ (l * v ^ 2) := by
  have ht₀ : 0 < t := by linarith
  obtain ⟨hr, hr', hs, _, _, _, he, _⟩ := h.exponential_parameters hv ht₀ ht' hhalf hf
  have hb := h.flat hhalf (sub_nonneg.mpr ht') (sub_lt_self 1 ht₀) (hf.plateau ht₀ hhalf)
  dsimp only at hb
  rw [sub_sub_cancel] at hb
  have hg := low_large ht ht' hr hr' hf.params.1 hf.params.2 hs hv hl (hb.1.trans hb.2) hlow
  rw [h.penalizedCapacity_split hl hv, he, log_mul (by norm_num) hv.ne']
  linarith only [hg, outputLoss_nonneg l (law f)]

/-- Smaller tail masses in Proposition 10, given the bound (47). -/
theorem low_of_peak (hv : 0 < v) (hl : 0 < l) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hhalf : f 0 = 1 / 2) (hf : ExponentialTail f t p)
    (hlow : 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹) ≤ p / t)
    (hpeak : penalizedCapacity l (law f) ≤ uniformJ l - t * tailEntropy f (1 - t) +
      3 * l * (t ^ 2 * excessVariance f t) / (2 * (1 - exp (-2 / t)))) :
    penalizedCapacity l (law f) < uniformJ (l * v ^ 2) := by
  have ht₁ : t ≤ 1 := by linarith
  obtain ⟨hr, hr', _, hs, hs', he, _, hv'⟩ := h.exponential_parameters hv ht ht₁ hhalf hf
  have hb := (h.flat hhalf (sub_nonneg.mpr ht₁) (sub_lt_self 1 ht) (hf.plateau ht hhalf)).1
  rw [sub_sub_cancel] at hb
  have hg := low_small ht ht' hr hr' hf.params.1 hs hs' he hv' hl hb hlow
  linarith only [hg, hpeak]

end UnifBest.IsNoise
