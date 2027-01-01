module

public import UnifBest.Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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
    Integrable (fun z => f z * g z) ↔ Integrable g (law f) := by
  rw [law, integrable_withDensity_iff_integrable_smul' h.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

theorem integral_mul (g : ℝ → ℝ) :
    (∫ z, f z * g z) = ∫ z, g z ∂law f := by
  rw [law, integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

theorem integrable : Integrable f := by
  let := h.probability
  simpa using h.integrable_mul_iff.mpr (integrable_const (μ := law f) (1 : ℝ))

theorem integral : (∫ z, f z) = 1 := by
  let := h.probability
  simpa using h.integral_mul (fun _ => 1)

theorem abs_eq (x : ℝ) : f |x| = f x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, ← h.symmetric x]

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

/-- The chord from `-y` to `y` has constant log-height. -/
theorem antitoneOn : AntitoneOn f (Ici 0) := by
  intro x hx y _ hxy
  rcases (h.nonneg y).eq_or_lt with hy | hy
  · rw [← hy]
    exact h.nonneg x
  have hs : x ∈ segment ℝ (-y) y :=
    Icc_subset_segment ⟨(neg_nonpos.mpr (le_trans hx hxy)).trans hx, hxy⟩
  have hneg : 0 < f (-y) := by rwa [← h.symmetric y]
  have hpos : 0 < f x := h.logConcave.1.segment_subset hneg hy hs
  apply (Real.log_le_log_iff hy hpos).mp
  simpa only [← h.symmetric y, min_self] using h.logConcave.ge_on_segment hneg hy hs

theorem le_zero (x : ℝ) : f x ≤ f 0 := by
  rw [← h.abs_eq x]
  exact h.antitoneOn le_rfl (abs_nonneg x) (abs_nonneg x)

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
    Integrable (fun z : ℝ => |z| ^ k) (law f) := by
  let := h.probability
  rcases hk with rfl | rfl
  · refine (h.finitePower.add (integrable_const (1 : ℝ))).mono' (by fun_prop) ?_
    exact Filter.Eventually.of_forall fun x => by
      simp only [pow_one, Real.norm_eq_abs, abs_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  · simpa only [sq_abs] using h.finitePower

/-- A Gaussian lower bound for the entropy integrand uses only the finite
second moment. The upper bound follows from the peak. -/
theorem integrable_entropy : Integrable (fun z => f z * Real.log (f z)) := by
  have hgauss : Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hlo := ((h.integrable_mul_iff.mpr h.finitePower).add hgauss).neg
  have hhi := h.integrable.mul_const (Real.log (f 0))
  refine integrable_of_le_of_le (h.measurable.mul h.measurable.log).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_) hlo hhi
  · change -(f x * x ^ 2 + Real.exp (-(x ^ 2))) ≤ f x * Real.log (f x)
    rcases (h.nonneg x).eq_or_lt with hx | hx
    · simpa [← hx] using (Real.exp_pos (-(x ^ 2))).le
    have ht := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-(x ^ 2))) hx)
    rw [Real.log_div (Real.exp_pos _).ne' hx.ne', Real.log_exp] at ht
    have hb := mul_le_mul_of_nonneg_right ht hx.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at hb
    nlinarith
  · rcases (h.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (h.le_zero x)) hx.le

theorem integral_Ioi : (∫ z in Ioi 0, f z) = 1 / 2 := by
  have he := integral_comp_abs (f := f)
  simp only [h.abs_eq, h.integral] at he
  linarith

theorem entropy_Ioi : (∫ z in Ioi 0, f z * Real.log (f z)) = -entropy f / 2 := by
  have he := integral_comp_abs (f := fun z => f z * Real.log (f z))
  simp only [h.abs_eq] at he
  unfold entropy
  linarith

theorem absMoment_Ioi (k : ℕ) :
    (∫ z in Ioi (0 : ℝ), f z * z ^ k) = absMoment f k / 2 := by
  have he := integral_comp_abs (f := fun z => f z * z ^ k)
  simp only [h.abs_eq] at he
  rw [absMoment, ← h.integral_mul]
  linarith

end UnifBest.IsNoise
