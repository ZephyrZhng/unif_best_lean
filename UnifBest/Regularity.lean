module

public import UnifBest.BoundedNoise
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Regularity of the noise density

The representative in `IsNoise` is even and log-concave on its positivity set.
This suffices to identify the essential peak with the value at the origin,
including for compactly supported densities with jumps at their endpoints.
We also justify the real-valued entropy and moments used in Theorem 2.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace UnifBest.IsNoise

variable {v : ℝ} {f : ℝ → ℝ} (h : IsNoise v f)
include h

theorem integrable_mul_iff {g : ℝ → ℝ} :
    Integrable (fun z => f z * g z) ↔ Integrable g (law f) :=
  h.boundedNoise.integrable_mul_iff

theorem integral_mul (g : ℝ → ℝ) :
    (∫ z, f z * g z) = ∫ z, g z ∂law f :=
  h.boundedNoise.integral_mul g

theorem integrable : Integrable f :=
  h.boundedNoise.integrable

theorem integral : (∫ z, f z) = 1 :=
  h.boundedNoise.integral

/-- A probability density cannot be supported on the singleton `{0}`. -/
theorem exists_pos : ∃ x : ℝ, 0 < x ∧ 0 < f x := by
  by_contra! hn
  have hz : f =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    have ha := hn |x| (abs_pos.mpr hx)
    rw [h.abs_eq x] at ha
    exact le_antisymm ha (h.nonneg x)
  have hi := h.integral
  rw [integral_congr_ae hz, integral_zero] at hi
  exact zero_ne_one hi

theorem interior_of_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : 0 < f y) :
    x ∈ interior {z | 0 < f z} := by
  have hneg : 0 < f (-y) := by rwa [← h.symmetric y]
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset (Icc_mem_nhds ((neg_lt_zero.mpr (hx.trans_lt hxy)).trans_le hx) hxy)
    (Icc_subset_segment.trans (h.logConcave.1.segment_subset hneg hy))

theorem zero_mem_interior : (0 : ℝ) ∈ interior {z | 0 < f z} := by
  obtain ⟨x, hx, hfx⟩ := h.exists_pos
  exact h.interior_of_lt le_rfl hx hfx

theorem pos_zero : 0 < f 0 := interior_subset h.zero_mem_interior

/-- Only interior continuity is asserted, since endpoint values may jump. -/
theorem continuousAt {x : ℝ} (hx : x ∈ interior {z | 0 < f z}) : ContinuousAt f x := by
  have hc := h.logConcave.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  apply ContinuousAt.congr hc.rexp
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
  exact Real.exp_log hz

theorem continuousAt_zero : ContinuousAt f 0 := h.continuousAt h.zero_mem_interior

theorem peak_eq : peak f = ENNReal.ofReal (f 0) := by
  refine le_antisymm (essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun x =>
    ENNReal.ofReal_le_ofReal (h.le_zero x))) ?_
  by_contra! hlt
  have hn : {x | peak f < ENNReal.ofReal (f x)} ∈ 𝓝 (0 : ℝ) :=
    (ENNReal.tendsto_ofReal h.continuousAt_zero) (Ioi_mem_nhds hlt)
  have he : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) ≤ peak f := ENNReal.ae_le_essSup _
  exact (Measure.measure_pos_of_mem_nhds volume hn).ne' (by simpa only [ae_iff, not_le] using he)

theorem peak_pos : 0 < peak f := by rw [h.peak_eq]; exact ENNReal.ofReal_pos.mpr h.pos_zero

theorem peak_lt_top : peak f < ⊤ := by rw [h.peak_eq]; exact ENNReal.ofReal_lt_top

theorem scale_eq : scale f = 1 / (2 * f 0) := by
  rw [scale, h.peak_eq, ENNReal.toReal_ofReal h.pos_zero.le]

theorem scale_pos : 0 < scale f := by
  rw [h.scale_eq]
  exact div_pos one_pos (mul_pos two_pos h.pos_zero)

theorem integrable_absMoment {k : ℕ} (hk : k = 1 ∨ k = 2) :
    Integrable (fun z : ℝ => |z| ^ k) (law f) :=
  h.boundedNoise.integrable_absMoment hk

theorem integrable_entropy : Integrable (fun z => f z * Real.log (f z)) :=
  h.boundedNoise.integrable_entropy

theorem integral_Ioi : (∫ z in Ioi 0, f z) = 1 / 2 :=
  h.boundedNoise.integral_Ioi

theorem entropy_Ioi : (∫ z in Ioi 0, f z * Real.log (f z)) = -entropy f / 2 :=
  h.boundedNoise.entropy_Ioi

theorem absMoment_Ioi (k : ℕ) :
    (∫ z in Ioi (0 : ℝ), f z * z ^ k) = absMoment f k / 2 :=
  h.boundedNoise.absMoment_Ioi k

end UnifBest.IsNoise
