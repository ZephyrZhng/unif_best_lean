module

public import UnifBest.Flow

/-!
# Splitting a convex potential at an interior radius

Extend the potential beyond the radius by the right tangent. Both
the resulting function and the remainder are convex. On a bounded
support the first function is bounded even if the potential diverges
at the endpoint. This gives admissible directions for Lemma 4.
-/

@[expose] public section
open Real Set

namespace UnifBest

noncomputable def potential (f : ℝ → ℝ) (x : ℝ) : ℝ := -log (f x)

/-- The potential followed by its right tangent, extended evenly. -/
noncomputable def cutPotential (f : ℝ → ℝ) (b x : ℝ) : ℝ :=
  potential f (min |x| b) + initialSlope f b * (|x| - min |x| b)

variable {v b : ℝ} {f : ℝ → ℝ}

namespace IsNoise

theorem potential_convex (h : IsNoise v f) :
    ConvexOn ℝ {x | 0 < f x} (potential f) := h.logConcave.neg

private theorem tangent_min (h : IsNoise v f) (hi : b ∈ interior {x | 0 < f x})
    {x : ℝ} (hx : 0 < f x) :
    potential f b - initialSlope f b * b ≤ potential f x - initialSlope f b * x := by
  have H := h.potential_convex
  rcases lt_trichotomy x b with h₁|rfl|h₁
  · have hs : slope (potential f) x b ≤ initialSlope f b :=
      (H.slope_le_leftDeriv_of_mem_interior hx hi h₁).trans
        (H.leftDeriv_le_rightDeriv_of_mem_interior hi)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h₁)] at hs
    linarith
  · exact le_rfl
  · have hs : initialSlope f b ≤ slope (potential f) b x :=
      H.rightDeriv_le_slope_of_mem_interior hi hx h₁
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h₁)] at hs
    linarith

private theorem tangent_nonneg (h : IsNoise v f) (hb : 0 < b)
    (hi : b ∈ interior {x | 0 < f x}) : 0 ≤ initialSlope f b := by
  have hx : 0 < f b := interior_subset hi
  have he := h.tangent_min hi h.pos_zero
  have hn : potential f 0 ≤ potential f b := neg_le_neg (log_le_log hx (h.le_zero b))
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ initialSlope f b * b) hb


private theorem clip_min {g : ℝ → ℝ} {S : Set ℝ} (hg : ConvexOn ℝ S g)
    (hb : b ∈ S) (hmin : ∀ x ∈ S, g b ≤ g x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≤ y) (hyb : y ≤ b) : g y ≤ g x := by
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  rcases hyb.eq_or_lt with rfl|hyb
  · exact hmin _ hx
  have hs := hg.slope_mono_adjacent hx hb hxy hyb
  have hn := hs.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmin _ hy))
    (sub_nonneg.mpr hyb.le))
  rw [div_le_iff₀ (sub_pos.mpr hxy), zero_mul, sub_nonpos] at hn
  exact hn

private theorem clip_max {g : ℝ → ℝ} {S : Set ℝ} (hg : ConvexOn ℝ S g)
    (hb : b ∈ S) (hmin : ∀ x ∈ S, g b ≤ g x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hbx : b ≤ x) (hxy : x ≤ y) : g x ≤ g y := by
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  rcases hbx.eq_or_lt with rfl|hbx
  · exact hmin _ hy
  have hs := hg.slope_mono_adjacent hb hy hbx hxy
  have hn := (div_nonneg (sub_nonneg.mpr (hmin _ hx)) (sub_nonneg.mpr hbx.le)).trans hs
  rw [le_div_iff₀ (sub_pos.mpr hxy), zero_mul, sub_nonneg] at hn
  exact hn

private theorem residual_convex (h : IsNoise v f) (b : ℝ) :
    ConvexOn ℝ {x | 0 < f x} (fun x => potential f x - initialSlope f b * x) := by
  refine ⟨h.logConcave.1, fun x hx y hy s t hs ht hst => ?_⟩
  have he := h.potential_convex.2 hx hy hs ht hst
  simp only [smul_eq_mul] at he ⊢
  linarith


private theorem cut_le (h : IsNoise v f) (hb : 0 < b) (hi : b ∈ interior {x | 0 < f x})
    {z m A : ℝ} (hm : 0 ≤ m) (hm' : m ≤ b) (hmA : m ≤ A) (hz : |z| ≤ A) :
    cutPotential f b z ≤ potential f m + initialSlope f b * (A - m) := by
  have hp : 0 < f b := interior_subset hi
  have hpos {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ b) : 0 < f u :=
    hp.trans_le (h.antitoneOn hu hb.le hu')
  have hc := h.tangent_nonneg hb hi
  unfold cutPotential
  rcases le_total |z| m with h₁|h₁
  · rw [min_eq_left (h₁.trans hm'), sub_self, mul_zero, add_zero]
    exact (neg_le_neg (log_le_log (hpos hm hm') (h.antitoneOn (abs_nonneg z) hm h₁))).trans
      (le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr hmA)))
  · have he := clip_min (h.residual_convex b) hp (fun _ => h.tangent_min hi)
      (hpos hm hm') (hpos (le_min (abs_nonneg z) hb.le) (min_le_right _ _))
      (le_min h₁ hm') (min_le_right _ _)
    linarith only [he, mul_le_mul_of_nonneg_left hz hc]

theorem cutPotential_convex (h : IsNoise v f) (hb : 0 < b)
    (hi : b ∈ interior {x | 0 < f x}) :
    ConvexOn ℝ {x | 0 < f x} (cutPotential f b) := by
  refine ⟨h.logConcave.1, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have hp : 0 < f b := interior_subset hi
  have hpos (z : ℝ) : 0 < f (min |z| b) :=
    hp.trans_le (h.antitoneOn (le_min (abs_nonneg z) hb.le) hb.le (min_le_right _ _))
  have he := h.potential_convex.2 (hpos x) (hpos y) hs ht hst
  simp only [smul_eq_mul] at he
  refine (h.cut_le hb hi (m := s * min |x| b + t * min |y| b) (A := s * |x| + t * |y|)
    (by positivity) ?_ ?_ ?_).trans ?_
  · nlinarith [min_le_right |x| b, min_le_right |y| b]
  · gcongr <;> exact min_le_left _ _
  · simpa [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s*x) (t*y)
  · unfold cutPotential
    linarith only [he]


theorem sub_cutPotential_convex (h : IsNoise v f) (hi : b ∈ interior {x | 0 < f x}) :
    ConvexOn ℝ {x | 0 < f x} (fun x => potential f x - cutPotential f b x) := by
  let g := fun x => potential f x - initialSlope f b * x
  have he (x : ℝ) : potential f x - cutPotential f b x = g (max |x| b) - g b := by
    have h₀ : potential f x = potential f |x| := by rw [potential, potential, h.abs_eq]
    unfold cutPotential g
    rcases le_total |x| b with h₁|h₁
    · rw [h₀, min_eq_left h₁, max_eq_right h₁]
      ring
    · rw [h₀, min_eq_right h₁, max_eq_left h₁]
      ring
  have hp : 0 < f b := interior_subset hi
  have hpos {x : ℝ} (hx : 0 < f x) : 0 < f (max |x| b) := by
    rcases max_choice |x| b with e|e
    · rwa [e, h.abs_eq]
    · rwa [e]
  refine ⟨h.logConcave.1, fun x hx y hy s t hs ht hst => ?_⟩
  have hz := h.logConcave.1 hx hy hs ht hst
  have hu := h.logConcave.1 (hpos hx) (hpos hy) hs ht hst
  have hg : ConvexOn ℝ {x | 0 < f x} g := h.residual_convex b
  have hle : max |s • x + t • y| b ≤ s • max |x| b + t • max |y| b := by
    simp only [smul_eq_mul]
    apply max_le
    · apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      gcongr <;> exact le_max_left _ _
    · linarith only [congrArg (· * b) hst, mul_le_mul_of_nonneg_left (le_max_right |x| b) hs,
        mul_le_mul_of_nonneg_left (le_max_right |y| b) ht]
  have hq := (clip_max hg hp (fun _ => h.tangent_min hi) (hpos hz) hu
    (le_max_right _ _) hle).trans (hg.2 (hpos hx) (hpos hy) hs ht hst)
  dsimp only
  rw [he, he x, he y]
  simp only [smul_eq_mul] at hq ⊢
  linarith only [hq, congrArg (· * g b) hst]


theorem cutPotential_continuous (h : IsNoise v f) (hb : 0 < b)
    (hi : b ∈ interior {x | 0 < f x}) : Continuous (cutPotential f b) := by
  have hc (x : ℝ) : min |x| b ∈ interior {x | 0 < f x} := by
    rcases (min_le_right |x| b).eq_or_lt with he|he
    · rwa [he]
    · exact h.interior_of_lt (le_min (abs_nonneg x) hb.le) he (interior_subset hi)
  apply continuous_iff_continuousAt.mpr
  intro x
  have h₁ : ContinuousAt (fun y => min |y| b) x := by fun_prop
  exact ((((h.continuousAt (hc x)).log (show f (min |x| b) ≠ 0 from
    (show 0 < f (min |x| b) from interior_subset (hc x)).ne')).neg).comp (f := fun y => min |y| b) h₁).add
    (continuousAt_const.mul (continuousAt_id.abs.sub h₁))

end IsNoise

theorem cutPotential_of_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ b) :
    cutPotential f b x = potential f x := by
  simp [cutPotential, abs_of_nonneg hx, min_eq_left hx']

theorem cutPotential_of_ge {x : ℝ} (hb : 0 ≤ b) (hx : b ≤ x) :
    cutPotential f b x = potential f b + initialSlope f b * (x - b) := by
  simp [cutPotential, abs_of_nonneg (hb.trans hx), min_eq_right hx]

end UnifBest
