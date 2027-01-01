module

public import UnifBest.GaussianInput

/-!
# The high-power comparison (5)

The threshold can depend on the competing noise law.
-/

public section

open Real MeasureTheory Filter Topology

namespace UnifBest.IsNoise

variable {u v : ℝ} {f : ℝ → ℝ} (h : IsNoise v f)
include h

theorem high_snr (hu : 0 < u) (hv : 0 < v) :
    let gap := (capacity u (uniformLaw v)).toReal - (capacity u (law f)).toReal
    let err := (1 / 2) * log (1 + v ^ 2 / (3 * u))
    entropy f - log (2 * v) - err ≤ gap ∧ gap ≤ entropy f - log (2 * v) + err := by
  have hun := uniformDensity_isNoise hv
  have he := hun.entropy_of_uniformLaw hv (law_uniformDensity v)
  have hlo := gaussian_lower hu hv hun
  have hhi := hun.capacity_gaussian hu hv
  rw [he, law_uniformDensity] at hlo hhi
  have hlog : log (2 * π * exp 1 * (u + v ^ 2 / 3)) =
      log (2 * π * exp 1 * u) + log (1 + v ^ 2 / (3 * u)) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  dsimp only
  constructor
  · linarith only [hlog, hlo, h.capacity_gaussian hu hv]
  · linarith only [hlog, hhi, gaussian_lower hu hv h]

theorem capacity_gap_tendsto (hv : 0 < v) :
    Tendsto (fun u => (capacity u (uniformLaw v)).toReal - (capacity u (law f)).toReal)
      atTop (𝓝 (entropy f - log (2 * v))) := by
  have he : Tendsto (fun u => (1 / 2) * log (1 + v ^ 2 / (3 * u))) atTop (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ => 3 * u) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).mpr tendsto_id
    simpa only [add_zero, log_one, mul_zero] using (((ht.const_div_atTop (v ^ 2)).const_add 1).log (by norm_num)).const_mul (1 / 2)
  have hl := he.const_sub (entropy f - log (2 * v))
  have hr := he.const_add (entropy f - log (2 * v))
  rw [sub_zero] at hl
  rw [add_zero] at hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
    ((eventually_gt_atTop 0).mono fun _ hu => (h.high_snr hu hv).1)
    ((eventually_gt_atTop 0).mono fun _ hu => (h.high_snr hu hv).2)

/-- Strict optimality against each fixed nonuniform competitor at sufficiently
high power. This is weaker than the all-powers assertion in Theorem 1. -/
theorem eventually_capacity_lt_uniform (hv : 0 < v) (hne : law f ≠ uniformLaw v) :
    ∀ᶠ u in atTop, capacity u (law f) < capacity u (uniformLaw v) := by
  have hpos := sub_pos.mpr ((h.entropy_min hv).lt_of_ne
    (fun he => hne ((h.entropy_min_eq_iff hv).mp he.symm)))
  filter_upwards [(h.capacity_gap_tendsto hv).eventually (lt_mem_nhds hpos),
    eventually_gt_atTop 0] with u hgap hu
  exact (ENNReal.toReal_lt_toReal (h.capacity_lt_top hu hv).ne
    (uniform_capacity_lt_top hu hv).ne).mp (sub_pos.mp hgap)

end UnifBest.IsNoise
