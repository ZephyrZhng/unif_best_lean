module

public import UnifBest.TestDensity
public import UnifBest.GaussianTest

/-!
# Finiteness and the two Gaussian upper bounds (3)

The supremum is over all admissible measures, including singular measures.
We prove a uniform finite bound in the extended nonnegative reals before
converting the supremum to real numbers.
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace UnifBest

variable {u v : ℝ} {f : ℝ → ℝ} {μ : Measure ℝ}

namespace IsNoise

variable (h : IsNoise v f)
include h

theorem information_gaussian (hu : 0 < u) (hv : 0 < v) (ha : Admissible u μ) :
    information μ (law f) < ⊤ ∧
    (information μ (law f)).toReal ≤ (1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) -
      entropy f := by
  let := ha.probability
  let := h.probability
  obtain ⟨q, hq, hpos, hp, hi, hle⟩ := exists_gaussian_test hu hv ha h
  refine ⟨(information_le_klDiv μ (law f) (law q)).trans_lt (h.klDiv_test hq hpos hp hi).1, ?_⟩
  linarith only [h.information_le_test hq hpos hp hi, hle]

theorem capacity_le_gaussian (hu : 0 < u) (hv : 0 < v) :
    capacity u (law f) ≤ ENNReal.ofReal
      ((1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) - entropy f) := by
  refine capacity_le_iff.mpr fun μ ha => ?_
  obtain ⟨ht, hle⟩ := h.information_gaussian hu hv ha
  exact (ENNReal.ofReal_toReal ht.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hle)

theorem capacity_lt_top (hu : 0 < u) (hv : 0 < v) : capacity u (law f) < ⊤ :=
  (h.capacity_le_gaussian hu hv).trans_lt ENNReal.ofReal_lt_top

theorem capacity_gaussian (hu : 0 < u) (hv : 0 < v) :
    (capacity u (law f)).toReal ≤
      (1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) - entropy f := by
  have hn := ENNReal.toReal_nonneg.trans (h.information_gaussian hu hv (admissible_zero hu.le)).2
  exact ENNReal.toReal_le_of_le_ofReal hn (h.capacity_le_gaussian hu hv)

theorem entropy_min (hv : 0 < v) : log (2 * v) ≤ entropy f := by
  have hh := mul_nonneg sharp_entropy_constant_pos.le h.entropy_gap.1
  exact sub_nonneg.mp (hh.trans (entropy_sharp hv h).1)

theorem entropy_min_eq_iff (hv : 0 < v) :
    entropy f = log (2 * v) ↔ law f = uniformLaw v := by
  refine ⟨fun he => ?_, h.entropy_of_uniformLaw hv⟩
  have hz : entropy f - minEntropy f = 0 := by
    apply le_antisymm _ h.entropy_gap.1
    apply nonpos_of_mul_nonpos_right _ sharp_entropy_constant_pos
    exact (entropy_sharp hv h).1.trans (sub_nonpos.mpr he.le)
  have hs : scale f = v := by
    rw [minEntropy_eq_log_two_mul_scale, he] at hz
    exact (mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
      (log_injOn_pos (mul_pos two_pos h.scale_pos) (mul_pos two_pos hv)
        (sub_eq_zero.mp hz).symm))
  exact hs ▸ h.entropy_endpoints.1.mp hz

theorem gaussian_bounds (hu : 0 < u) (hv : 0 < v) :
    (capacity u (law f)).toReal ≤
        (1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) - entropy f ∧
      (1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) - entropy f ≤
        (1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) - log (2 * v) :=
  ⟨h.capacity_gaussian hu hv, sub_le_sub_left (h.entropy_min hv) _⟩

end IsNoise

theorem uniform_capacity_lt_top (hu : 0 < u) (hv : 0 < v) : capacity u (uniformLaw v) < ⊤ := by
  rw [← law_uniformDensity]
  exact (uniformDensity_isNoise hv).capacity_lt_top hu hv

/-- All finiteness and integrability obligations from the original blueprint. -/
theorem regularity_theorem : RegularityStatement := by
  intro v hv f h
  exact ⟨h.peak_pos, h.peak_lt_top, h.integrable_entropy, fun _ hk => h.integrable_absMoment hk,
    fun _ hu => ⟨h.capacity_lt_top hu hv, uniform_capacity_lt_top hu hv⟩⟩

end UnifBest
