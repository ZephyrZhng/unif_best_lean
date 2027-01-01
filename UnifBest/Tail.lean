module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tail integrals for the conditioning argument

We keep the original density on the positive half-line. The factor two in
the law of the absolute value cancels from the conditional scale and entropy.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

noncomputable section

namespace UnifBest

def tail (f : ℝ → ℝ) (b : ℝ) : ℝ := ∫ y in Ioi b, f y

def tailScale (f : ℝ → ℝ) (b : ℝ) : ℝ := tail f b / f b

def tailEntropy (f : ℝ → ℝ) (b : ℝ) : ℝ :=
  Real.log (f b) - tail (fun y => f y * Real.log (f y)) b / tail f b

def tailMoment (f : ℝ → ℝ) (k : ℕ) (b : ℝ) : ℝ :=
  ∫ y in Ioi b, f y * (y - b) ^ k

variable {f : ℝ → ℝ} {b : ℝ}

theorem tail_continuous (hi : Integrable f) : Continuous (tail f) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have h : ContinuousOn (tail f) (Ici (y - 1)) :=
    hi.integrableOn.continuousOn_Ici_primitive_Ioi
  exact h.continuousAt (Ici_mem_nhds (sub_lt_self _ zero_lt_one))

theorem tail_hasDerivAt (hi : Integrable f) (hc : ContinuousAt f b) :
    HasDerivAt (tail f) (-f b) b := by
  have hd := intervalIntegral.integral_hasDerivAt_left
    (hi.intervalIntegrable (b := b)) hi.aestronglyMeasurable.stronglyMeasurableAtFilter hc
  apply (hd.add_const (tail f b)).congr_of_eventuallyEq
  exact Eventually.of_forall fun _ =>
    (intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn).symm

theorem tail_antitone (hi : Integrable f) (hn : ∀ z, 0 ≤ f z) : Antitone (tail f) := by
  intro a b hab
  exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall hn)
    (Eventually.of_forall fun _ hx => Ioi_subset_Ioi hab hx)

theorem tail_tendsto_zero (f : ℝ → ℝ) : Tendsto (tail f) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero (b := id) tendsto_id

theorem tail_exists_gt (hs : 0 < tail f b) : ∃ y > b, 0 < f y := by
  by_contra! h
  exact hs.not_ge (setIntegral_nonpos measurableSet_Ioi h)

end UnifBest
