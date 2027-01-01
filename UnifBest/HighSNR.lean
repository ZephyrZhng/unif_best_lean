module

public import UnifBest.GeneralHighSNR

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
    entropy f - log (2 * v) - err ≤ gap ∧ gap ≤ entropy f - log (2 * v) + err :=
  h.centeredDensity.high_snr hu hv

theorem capacity_gap_tendsto (hv : 0 < v) :
    Tendsto (fun u => (capacity u (uniformLaw v)).toReal - (capacity u (law f)).toReal)
      atTop (𝓝 (entropy f - log (2 * v))) :=
  h.centeredDensity.capacity_gap_tendsto hv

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
