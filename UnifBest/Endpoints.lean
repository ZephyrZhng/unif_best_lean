module

public import UnifBest.Basic
public import UnifBest.Regularity
public import UnifBest.Tail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two equality cases in the entropy sandwich

At the lower endpoint the density is constant wherever it is positive.
At the upper endpoint the density is proportional to its own tail.
Both premises are almost-everywhere statements on the positive half-line.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace UnifBest.IsNoise

private theorem ae_abs_of_Ioi {p : ℝ → Prop}
    (hp : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), p y) : ∀ᵐ y ∂volume, p |y| := by
  have ha := (ae_restrict_iff' measurableSet_Ioi).mp hp
  filter_upwards [ha, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ha,
    Measure.ae_ne volume (0 : ℝ)] with y hy hn hy0
  rcases lt_or_gt_of_ne hy0 with h | h
  · rw [abs_of_neg h]
    exact hn (neg_pos.mpr h)
  · rw [abs_of_pos h]
    exact hy h

variable {v : ℝ} {f : ℝ → ℝ} (h : IsNoise v f)
include h

/-- If the density takes only its peak and zero as values almost everywhere,
it is uniform. At the candidate radius the two possible signs of `f` yield
opposite inequalities against the same unit-mass comparison density. -/
theorem uniform_of_ae_const
    (he : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), 0 < f y → f y = f 0) :
    law f = uniformLaw (scale f) := by
  let m := scale f
  have hm : 0 < m := h.scale_pos
  have hp := h.pos_zero
  have hv : 2 * m * f 0 = 1 := by
    dsimp [m]
    rw [h.scale_eq]
    field_simp
  let u := (Icc (-m) m).indicator (fun _ => f 0)
  have hu : Integrable u := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (measure_Icc_lt_top.ne))
  have hmass : (∫ z, u z) = 1 := by
    rw [show u = _ from rfl, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
    linarith
  rw [uniformLaw_eq_symmetric, show 1 / (2 * scale f) = f 0 from
    (div_eq_iff (mul_pos two_pos hm).ne').mpr (by rw [mul_comm]; exact hv.symm)]
  apply law_congr
  have hu' : (fun z => if |z| ≤ m then f 0 else 0) = u := by
    funext z
    simp only [u, indicator, mem_Icc, abs_le]
  rw [hu']
  rcases (h.nonneg m).eq_or_lt with hz | hz
  · refine (integral_eq_iff_of_ae_le h.integrable hu ?_).mp (h.integral.trans hmass.symm)
    refine Eventually.of_forall fun z => ?_
    by_cases hs : |z| ≤ m
    · rw [show u z = f 0 from indicator_of_mem (abs_le.mp hs) _]
      exact h.le_zero z
    rw [show u z = 0 from indicator_of_notMem (mt abs_le.mpr hs) _, hz, ← h.abs_eq z]
    exact h.antitoneOn hm.le (abs_nonneg z) (le_of_not_ge hs)
  · refine ((integral_eq_iff_of_ae_le hu h.integrable ?_).mp (hmass.trans h.integral.symm)).symm
    filter_upwards [ae_abs_of_Ioi he] with z hz'
    by_cases hs : |z| ≤ m
    · rw [show u z = f 0 from indicator_of_mem (abs_le.mp hs) _, ← h.abs_eq z]
      exact (hz' (hz.trans_le (h.antitoneOn (abs_nonneg z) hm.le hs))).symm.le
    rw [show u z = 0 from indicator_of_notMem (mt abs_le.mpr hs) _]
    exact h.nonneg z

/-- The a.e. density equation gives a continuous representative on the open
half-line. The first fundamental theorem of calculus therefore gives a
pointwise differential equation for the tail. -/
private theorem exponential_tail
    (he : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), f y = tail f y / scale f)
    {y : ℝ} (hy : 0 < y) :
    tail f y = Real.exp (-y / scale f) / 2 := by
  let m := scale f
  have hc := tail_continuous h.integrable
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (tail f) (-(tail f x / m)) x := by
    have ht : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 (tail f x / m)) := by
      apply (((hc.div_const m).tendsto x).mono_left inf_le_left).congr'
      filter_upwards [mem_inf_of_left (Ioi_mem_nhds hx),
        mem_inf_of_right ((ae_restrict_iff' measurableSet_Ioi).mp he)] with z hz heq
      exact (heq hz).symm
    have hd' := intervalIntegral.integral_hasDerivAt_of_tendsto_ae_left
      (h.integrable.intervalIntegrable (b := x))
      h.integrable.aestronglyMeasurable.stronglyMeasurableAtFilter ht
    apply (hd'.add_const (tail f x)).congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => (intervalIntegral.integral_interval_add_Ioi
      h.integrable.integrableOn h.integrable.integrableOn).symm
  let F := fun x => tail f x * Real.exp (x / m)
  have hcF : Continuous F := hc.mul (continuous_id.div_const m).rexp
  have hdF (x : ℝ) (hx : x ∈ Ioo 0 y) : HasDerivAt F 0 x := by
    convert (hd x hx.1).mul ((hasDerivAt_id' x).div_const m).exp using 1
    ring
  obtain ⟨c, _, hs⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hy hcF.continuousOn hdF
  have hh : F y = F 0 := sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right
    (sub_ne_zero.mpr hy.ne'))
  have h0 : tail f 0 = 1 / 2 := h.integral_Ioi
  simp only [F, h0, zero_div, Real.exp_zero, mul_one] at hh
  rw [neg_div, Real.exp_neg]
  change tail f y = (Real.exp (y / m))⁻¹ / 2
  rw [← one_div, div_right_comm, eq_div_iff (Real.exp_pos _).ne']
  exact hh

/-- The upper entropy endpoint forces exponential tails, hence a Laplace law.
The hypothesis only concerns positive density values; monotonicity handles
the remaining points, including any finite right support endpoint. -/
theorem laplace_of_ae_tail
    (he : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      0 < f y → f y / f 0 = tail f y / tail f 0) :
    law f = laplaceLaw (scale f) := by
  have hprop : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), f y = tail f y / scale f := by
    filter_upwards [he, ae_restrict_mem measurableSet_Ioi] with y hy hpos
    rcases (h.nonneg y).eq_or_lt with hz | hz
    · have ht : tail f y = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro z hz'
        exact le_antisymm ((h.antitoneOn (le_of_lt hpos) (le_trans (le_of_lt hpos)
          (le_of_lt hz')) (le_of_lt hz')).trans hz.ge) (h.nonneg z)
      rw [ht, zero_div, hz]
    have hh := hy hz
    have hp := h.pos_zero
    rw [show tail f 0 = 1 / 2 from h.integral_Ioi] at hh
    rw [h.scale_eq]
    field_simp at hh ⊢
    linarith
  apply law_congr
  filter_upwards [ae_abs_of_Ioi hprop, Measure.ae_ne volume (0 : ℝ)] with z hz hz'
  rw [← h.abs_eq z, hz, h.exponential_tail hprop (abs_pos.mpr hz'), div_div]

end UnifBest.IsNoise
