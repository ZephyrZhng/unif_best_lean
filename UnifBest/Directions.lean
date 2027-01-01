module

public import UnifBest.SplitPotential
public import UnifBest.StraightTail

/-!
# Three independent perturbation directions

If the log-density bends after the end of the plateau, two distinct
cut potentials and the constant function are linearly independent
in the interior of the support. Their Jensen deficits are controlled
by the deficit of the original potential.
-/

public section
open Real Set

namespace UnifBest.IsNoise

variable {v : ℝ} {f : ℝ → ℝ}

private theorem deficit_bound {V P : ℝ → ℝ} {S : Set ℝ} (hp : ConvexOn ℝ S P)
    (hq : ConvexOn ℝ S (fun x => V x - P x)) {x y r s t : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hr : |r| ≤ 1 / 4) :
    4 * r * (s * P x + t * P y - P (s * x + t * y)) ≤
      s * V x + t * V y - V (s * x + t * y) := by
  have h₁ := hp.2 hx hy hs ht hst
  have h₂ := hq.2 hx hy hs ht hst
  simp only [smul_eq_mul] at h₁ h₂
  linarith only [h₂, mul_le_of_le_one_left (sub_nonneg.mpr h₁)
    (show 4 * r ≤ 1 by linarith [(abs_le.mp hr).2])]

/-- Both signs of a small linear combination preserve convexity
of the potential after subtraction of twice that combination. -/
theorem cut_combination_convex (h : IsNoise v f) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hbi : b ∈ interior {x | 0 < f x}) (hdi : d ∈ interior {x | 0 < f x})
    (a : ℝ) {r q : ℝ} (hr : |r| ≤ 1 / 4) (hq : |q| ≤ 1 / 4) :
    ConvexOn ℝ {x | 0 < f x} (fun x => potential f x -
      2 * (a + r * cutPotential f b x + q * cutPotential f d x)) := by
  refine ⟨h.logConcave.1, fun x hx y hy s t hs ht hst => ?_⟩
  have h₁ := deficit_bound (h.cutPotential_convex hb hbi) (h.sub_cutPotential_convex hbi)
    hx hy hs ht hst hr
  have h₂ := deficit_bound (h.cutPotential_convex hd hdi) (h.sub_cutPotential_convex hdi)
    hx hy hs ht hst hq
  simp only [smul_eq_mul]
  linarith only [h₁, h₂, congrArg (· * a) hst]


theorem independent_cuts (h : IsNoise v f) (hs : ¬ StraightTail f) :
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧ b ∈ interior {x | 0 < f x} ∧
      d ∈ interior {x | 0 < f x} ∧ ∀ a r q : ℝ, r ≠ 0 ∨ q ≠ 0 →
        ∃ u ∈ interior {x | 0 < f x},
          a + r * cutPotential f b u + q * cutPotential f d u ≠ 0 := by
  unfold StraightTail at hs
  push Not at hs
  obtain ⟨x,y,z,w,hx,hxy,hyz,hzw,hdrop,hpw,hn⟩ := hs
  have hx' := hx.lt_of_ne (by rintro rfl; exact lt_irrefl _ hdrop)
  have hy := hx.trans hxy.le
  have hz := hy.trans hyz.le
  have hxz := hxy.trans hyz
  have hix := h.interior_of_lt hx (hxz.trans hzw) hpw
  have hiy := h.interior_of_lt hy (hyz.trans hzw) hpw
  have hiz := h.interior_of_lt hz hzw hpw
  refine ⟨x,z,hx',hx.trans_lt hxz,hix,hiz,fun a r q hrq => ?_⟩
  by_contra! H
  have H₀ := H _ h.zero_mem_interior
  have Hx := H x hix
  have Hy := H y hiy
  have Hz := H z hiz
  rw [cutPotential_of_le le_rfl hx, cutPotential_of_le le_rfl hz] at H₀
  rw [cutPotential_of_le hx le_rfl, cutPotential_of_le hx hxz.le] at Hx
  rw [cutPotential_of_ge hx hxy.le, cutPotential_of_le hy hyz.le] at Hy
  rw [cutPotential_of_ge hx hxz.le, cutPotential_of_le hz le_rfl] at Hz
  have hq : q = 0 := by
    by_contra hq
    apply hn
    apply mul_left_cancel₀ hq
    unfold potential at Hx Hy Hz
    linear_combination (y - x) * Hz - (z - x) * Hy + (z - y) * Hx
  have hr := hrq.resolve_right (not_not.mpr hq)
  have hp : 0 < f x := interior_subset hix
  have hneq : potential f 0 ≠ potential f x := (neg_lt_neg (log_lt_log hp hdrop)).ne
  apply hneq
  apply mul_left_cancel₀ hr
  rw [hq] at H₀ Hx
  linarith only [H₀,Hx]

end UnifBest.IsNoise
