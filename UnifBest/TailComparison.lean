module

public import UnifBest.Tail
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Comparison up to a possibly finite support endpoint

The left side A of (16) tends to zero at infinity. If A exceeds B at a
threshold, stop where A has dropped to half the excess. The tail still has
positive mass there, so we only compare derivatives on an interior compact
interval. This works for both bounded and unbounded supports.
-/

public section

open MeasureTheory Filter Set Topology

namespace UnifBest

/-- Right derivatives suffice. The second conclusion forces the two
derivatives to agree at every interior contact point. -/
theorem tail_comparison {A B A' B' S : ℝ → ℝ}
    (hS : Antitone S) (hsc : Continuous S) (hc : Continuous A) (ht : Tendsto A atTop (𝓝 0))
    (hp : ∀ y, 0 ≤ y → 0 < A y → 0 < S y)
    (hB : ∀ y, 0 ≤ y → 0 < S y → 0 ≤ B y)
    (hbc : ∀ y, 0 ≤ y → 0 < S y → ContinuousAt B y)
    (hda : ∀ y, 0 ≤ y → 0 < S y → HasDerivWithinAt A (A' y) (Ioi y) y)
    (hdb : ∀ y, 0 ≤ y → 0 < S y → HasDerivWithinAt B (B' y) (Ioi y) y)
    (hle : ∀ y, 0 ≤ y → 0 < S y → B' y ≤ A' y)
    {b : ℝ} (hb : 0 ≤ b) (hs : 0 < S b) :
    A b ≤ B b ∧ (A b = B b → B' b = A' b) := by
  have bound (a : ℝ) (ha : 0 ≤ a) (hsa : 0 < S a) : A a ≤ B a := by
    by_contra! hlt
    let ε := (A a - B a) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
    have hε' : ε ≤ A a := by unfold ε; linarith [hB a ha hsa]
    obtain ⟨z, haz, hz⟩ := ((eventually_ge_atTop a).and (ht.eventually (gt_mem_nhds hε))).exists
    obtain ⟨c, ⟨hac, _⟩, he⟩ := intermediate_value_Icc' haz hc.continuousOn ⟨hz.le, hε'⟩
    have hsc := hp c (ha.trans hac) (he.symm ▸ hε)
    have hs' : ∀ y ≤ c, 0 < S y := fun _ hy => hsc.trans_le (hS hy)
    have hcont : ContinuousOn (B - A) (Icc a c) := by
      intro y hy
      exact ((hbc y (ha.trans hy.1) (hs' y hy.2)).sub hc.continuousAt).continuousWithinAt
    have hder : ∀ y ∈ Ico a c,
        HasDerivWithinAt (B - A) ((B' - A') y) (Ici y) y := by
      intro y hy
      exact ((hdb y (ha.trans hy.1) (hs' y hy.2.le)).sub
        (hda y (ha.trans hy.1) (hs' y hy.2.le))).Ici_of_Ioi
    have hcomp := image_le_of_deriv_right_le_deriv_boundary hcont hder
      (B := fun _ => (B - A) a) (B' := fun _ => 0) le_rfl continuousOn_const
      (fun y _ => hasDerivWithinAt_const y _ _)
      (fun y hy => sub_nonpos.mpr (hle y (ha.trans hy.1) (hs' y hy.2.le)))
      (right_mem_Icc.mpr hac)
    simp only [Pi.sub_apply] at hcomp
    unfold ε at he
    linarith [hB c (ha.trans hac) hsc]
  refine ⟨bound b hb hs, fun he => le_antisymm (hle b hb hs) ?_⟩
  by_contra! hlt
  have hd := ((hdb b hb hs).sub (hda b hb hs)).Ici_of_Ioi
  have hf := hd.liminf_right_slope_le (sub_neg.mpr hlt)
  have hnear : ∀ᶠ y in 𝓝[>] b, 0 < S y :=
    (hsc.continuousWithinAt (s := Ioi b) (x := b)).eventually (lt_mem_nhds hs)
  obtain ⟨y, hy, hby, hsy⟩ := (hf.and_eventually
    ((show ∀ᶠ y in 𝓝[>] b, b < y from self_mem_nhdsWithin).and hnear)).exists
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hby)] at hy
  simp only [Pi.sub_apply, he, sub_self, sub_zero, zero_mul] at hy
  have hay : 0 ≤ y := hb.trans hby.le
  exact (sub_nonneg.mpr (bound y hay hsy)).not_gt hy

end UnifBest
