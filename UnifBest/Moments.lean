module

public import UnifBest.Induction
public import UnifBest.Endpoints
public import UnifBest.Extremizers

/-!
# Moment interpolation and sharp entropy bounds

Putting b = 0 in (16) undoes the conditioning. The entropy endpoints
identify the two laws. Explicit integration proves the converse.
-/

public section

open MeasureTheory Real Set

namespace UnifBest

variable {v : ℝ} {f : ℝ → ℝ}

namespace IsNoise

variable (h : IsNoise v f)
include h

theorem tail_zero : tail f 0 = 1 / 2 := h.integral_Ioi

theorem tail_zero_pos : 0 < tail f 0 := by rw [h.tail_zero]; norm_num

theorem tailScale_zero : tailScale f 0 = scale f := by
  rw [tailScale, h.tail_zero, h.scale_eq]
  ring

theorem tailEntropy_zero : tailEntropy f 0 = entropy f - minEntropy f := by
  rw [tailEntropy, h.tail_zero, tail, h.entropy_Ioi, minEntropy, h.peak_eq,
    ENNReal.toReal_ofReal h.pos_zero.le]
  ring

theorem tailMoment_zero (k : ℕ) : tailMoment f k 0 = absMoment f k / 2 := by
  simpa only [tailMoment, sub_zero] using h.absMoment_Ioi k

theorem entropy_gap : 0 ≤ entropy f - minEntropy f ∧ entropy f - minEntropy f ≤ 1 := by
  have hx := h.tail_initial le_rfl h.tail_zero_pos
  rw [← h.tailEntropy_zero]
  exact ⟨hx.1, hx.2.1⟩

theorem entropy_endpoints :
    (entropy f - minEntropy f = 0 ↔ law f = uniformLaw (scale f)) ∧
    (entropy f - minEntropy f = 1 ↔ law f = laplaceLaw (scale f)) := by
  obtain ⟨_, h₀, h₁, _⟩ := tailEntropy_of_cdf h.measurable h.nonneg h.integrable.integrableOn
    h.pos_zero h.tail_zero_pos (h.tailSlope_nonneg le_rfl h.tail_zero_pos)
    (h.tail_cdf le_rfl h.tail_zero_pos)
  rw [h.tailEntropy_zero] at h₀ h₁
  refine ⟨⟨fun e => h.uniform_of_ae_const (h₀.mp e), fun e => ?_⟩,
    ⟨fun e => h.laplace_of_ae_tail (h₁.mp e), fun e => ?_⟩⟩
  · rw [h.entropy_of_uniformLaw h.scale_pos e, minEntropy_eq_log_two_mul_scale, sub_self]
  · rw [h.entropy_of_laplaceLaw h.scale_pos e, minEntropy_eq_log_two_mul_scale]
    ring

/-- Theorem 2, including the equality criterion separately for each k. -/
theorem moment_interpolation {k : ℕ} (hk : k = 1 ∨ k = 2) :
    absMoment f k ≤ interpolatedMoment f k ∧
    (absMoment f k = interpolatedMoment f k ↔
      law f = uniformLaw (scale f) ∨ law f = laplaceLaw (scale f)) := by
  obtain ⟨hle, heq⟩ := h.tail_moment_and_contact hk le_rfl h.tail_zero_pos
  rw [h.tailMoment_zero, momentMajorant, h.tail_zero, h.tailScale_zero,
    h.tailEntropy_zero] at hle heq
  have hp : 0 < (k : ℝ) + 1 := by positivity
  refine ⟨?_, ⟨fun he => ?_, h.absMoment_eq_of_extremizer k⟩⟩
  · rw [interpolatedMoment_eq h.scale_pos, le_div_iff₀ hp]
    linarith only [hle]
  · rw [interpolatedMoment_eq h.scale_pos, eq_div_iff hp.ne'] at he
    rw [← h.entropy_endpoints.1, ← h.entropy_endpoints.2]
    exact heq (by linarith only [he])

end IsNoise

/-- The statement in the original blueprint, without additional hypotheses. -/
theorem moment_theorem : MomentStatement :=
  fun _ _ _ h _ hk => h.moment_interpolation hk

/-- The sharp entropy inequality (7) and its equality cases. -/
theorem entropy_sharp (hv : 0 < v) (h : IsNoise v f) :
    (1 - log 6 / 2) * (entropy f - minEntropy f) ≤ entropy f - log (2 * v) ∧
    ((1 - log 6 / 2) * (entropy f - minEntropy f) = entropy f - log (2 * v) ↔
      law f = uniformLaw (scale f) ∨ law f = laplaceLaw (scale f)) := by
  rw [← h.secondMoment_bound_iff hv, ← h.secondMoment_eq_iff hv]
  exact h.moment_interpolation (Or.inr rfl)

end UnifBest
