module

public import UnifBest.Regularity
public import UnifBest.Tail
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Differential identities and CDF bounds for the tail

The right derivative of the negative logarithm exists at every nonterminal
threshold. This lets us use the flow even at nondifferentiable points.
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace UnifBest

def initialSlope (f : ℝ → ℝ) (b : ℝ) : ℝ :=
  derivWithin (fun z => -Real.log (f z)) (Ioi b) b

def tailSlope (f : ℝ → ℝ) (b : ℝ) : ℝ := tailScale f b * initialSlope f b

namespace IsNoise

variable {f : ℝ → ℝ} {v b : ℝ} (h : IsNoise v f)
include h

theorem interior_of_tail (hb : 0 ≤ b) (hs : 0 < tail f b) :
    b ∈ interior {z | 0 < f z} := by
  obtain ⟨y, hy, hy'⟩ := tail_exists_gt hs
  exact h.interior_of_lt hb hy hy'

theorem pos_of_tail (hb : 0 ≤ b) (hs : 0 < tail f b) : 0 < f b :=
  interior_subset (h.interior_of_tail hb hs)

theorem tailScale_pos (hb : 0 ≤ b) (hs : 0 < tail f b) : 0 < tailScale f b :=
  div_pos hs (h.pos_of_tail hb hs)

theorem continuousAt_tailScale (hb : 0 ≤ b) (hs : 0 < tail f b) :
    ContinuousAt (tailScale f) b :=
  (tail_continuous h.integrable).continuousAt.div
    (h.continuousAt (h.interior_of_tail hb hs)) (h.pos_of_tail hb hs).ne'

theorem continuousAt_tailEntropy (hb : 0 ≤ b) (hs : 0 < tail f b) :
    ContinuousAt (tailEntropy f) b :=
  ((h.continuousAt (h.interior_of_tail hb hs)).log (h.pos_of_tail hb hs).ne').sub
    ((tail_continuous h.integrable_entropy).continuousAt.div
      (tail_continuous h.integrable).continuousAt hs.ne')

theorem initialSlope_nonneg (hb : 0 ≤ b) (hs : 0 < tail f b) : 0 ≤ initialSlope f b := by
  have he := h.logConcave.neg.rightDeriv_eq_sInf_slope_of_mem_interior (h.interior_of_tail hb hs)
  unfold initialSlope
  simp only [Pi.neg_def] at he
  rw [he]
  apply le_csInf
  · obtain ⟨y, hy, hy'⟩ := tail_exists_gt hs
    exact ⟨_, y, ⟨hy', hy⟩, rfl⟩
  rintro _ ⟨y, ⟨hy', hy⟩, rfl⟩
  simp only [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (neg_le_neg (Real.log_le_log hy'
    (h.antitoneOn hb (hb.trans hy.le) hy.le)))) (sub_nonneg.mpr hy.le)

theorem tailSlope_nonneg (hb : 0 ≤ b) (hs : 0 < tail f b) : 0 ≤ tailSlope f b :=
  mul_nonneg (h.tailScale_pos hb hs).le (h.initialSlope_nonneg hb hs)

theorem log_rightDeriv (hb : 0 ≤ b) (hs : 0 < tail f b) :
    HasDerivWithinAt (fun z => log (f z)) (-initialSlope f b) (Ioi b) b := by
  have hd := h.logConcave.neg.hasDerivWithinAt_rightDeriv_of_mem_interior (h.interior_of_tail hb hs)
  simpa only [neg_neg, Pi.neg_def, initialSlope] using hd.neg

theorem density_rightDeriv (hb : 0 ≤ b) (hs : 0 < tail f b) :
    HasDerivWithinAt f (f b * -initialSlope f b) (Ioi b) b := by
  have ht := h.pos_of_tail hb hs
  have hd := (h.log_rightDeriv hb hs).exp
  rw [Real.exp_log ht] at hd
  refine hd.congr_of_eventuallyEq ?_ (Real.exp_log ht).symm
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp (h.interior_of_tail hb hs))] with z hz
  exact (Real.exp_log hz).symm

/-- First identity of `eqn:flow`, using the right derivative. -/
theorem tailScale_rightDeriv (hb : 0 ≤ b) (hs : 0 < tail f b) :
    HasDerivWithinAt (tailScale f) (tailSlope f b - 1) (Ioi b) b := by
  have ht := h.pos_of_tail hb hs
  have hd := (tail_hasDerivAt h.integrable (h.continuousAt (h.interior_of_tail hb hs)))
  convert hd.hasDerivWithinAt.div (h.density_rightDeriv hb hs) ht.ne' using 1
  · rfl
  unfold tailSlope tailScale
  field_simp
  ring

/-- Second identity of `eqn:flow`, using the right derivative. -/
theorem tailEntropy_rightDeriv (hb : 0 ≤ b) (hs : 0 < tail f b) :
    HasDerivWithinAt (tailEntropy f)
      ((tailEntropy f b - tailSlope f b) / tailScale f b) (Ioi b) b := by
  have ht := h.pos_of_tail hb hs
  have hc := h.continuousAt (h.interior_of_tail hb hs)
  have hd := tail_hasDerivAt h.integrable hc
  have hd' := tail_hasDerivAt h.integrable_entropy (hc.mul (hc.log ht.ne'))
  convert (h.log_rightDeriv hb hs).sub (hd'.div hd hs.ne').hasDerivWithinAt using 1
  · rfl
  unfold tailEntropy tailSlope tailScale
  field_simp
  ring

/-- A supporting line of the log-density gives an exponential majorant.
Its integral gives the upper CDF inequality even when `y` is outside the support. -/
theorem integrated_tangent (hb : 0 ≤ b) (hs : 0 < tail f b)
    (y : ℝ) (hy : b < y) :
    initialSlope f b * (tail f b - tail f y) ≤ f b - f y := by
  let c := initialSlope f b
  have hc : 0 ≤ c := h.initialSlope_nonneg hb hs
  have hp := h.pos_of_tail hb hs
  let g := fun t => exp (log (f b) - c * (t - b))
  have hgb : g b = f b := by simp [g, Real.exp_log hp]
  have hf (t : ℝ) (ht : b ≤ t) : f t ≤ g t := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hgb.ge
    rcases (h.nonneg t).eq_or_lt with hf | hf
    · exact hf.ge.trans (Real.exp_pos _).le
    apply (Real.log_le_log_iff hf (Real.exp_pos _)).mp
    rw [Real.log_exp]
    have hsl := h.logConcave.slope_le_of_hasDerivWithinAt_Ioi hp hf ht (h.log_rightDeriv hb hs)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr ht)] at hsl
    unfold c
    linarith
  have hder (t : ℝ) : HasDerivAt (fun x => -g x) (c * g t) t := by
    have h' := (((((hasDerivAt_id' t).sub_const b).const_mul c).const_sub (log (f b))).exp).neg
    simpa [g, mul_comm, Pi.neg_def] using! h'
  have hi : IntervalIntegrable (fun t => c * g t) volume b y :=
    (show Continuous (fun t => c * g t) by unfold g; fun_prop).intervalIntegrable _ _
  calc
    _ = ∫ t in b..y, c * f t := by
      rw [intervalIntegral.integral_const_mul, tail, tail,
        intervalIntegral.integral_Ioi_sub_Ioi h.integrable.integrableOn hy.le]
    _ ≤ ∫ t in b..y, c * g t :=
      intervalIntegral.integral_mono_on hy.le (h.integrable.const_mul c).intervalIntegrable hi
        fun t ht => mul_le_mul_of_nonneg_left (hf t ht.1) hc
    _ = -g y - -g b := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hi
    _ ≤ f b - f y := by linarith [hf y hy.le]

/-- Letting the upper integration limit tend to infinity bounds the initial
slope even when the support is bounded. -/
theorem tailSlope_le_one (hb : 0 ≤ b) (hs : 0 < tail f b) : tailSlope f b ≤ 1 := by
  have hlim : Tendsto (fun y => initialSlope f b * (tail f b - tail f y))
      atTop (𝓝 (initialSlope f b * tail f b)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := initialSlope f b)).mul
        ((tendsto_const_nhds (x := tail f b)).sub (tail_tendsto_zero f))
  have he : initialSlope f b * tail f b ≤ f b := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop b] with y hy
    exact (h.integrated_tangent hb hs y hy).trans (sub_le_self _ (h.nonneg y))
  unfold tailSlope tailScale
  rw [div_mul_eq_mul_div, div_le_iff₀ (h.pos_of_tail hb hs), one_mul, mul_comm]
  exact he

/-- The slope of a chord of fixed length in `log f` decreases as the chord
slides to the right. This is submultiplicativity after conditioning. -/
theorem tail_submultiplicative (hb : 0 ≤ b) {y z : ℝ} (hy : b ≤ y) (hz : 0 < z) :
    f (y + z) * f b ≤ f y * f (b + z) := by
  rcases (h.nonneg (y + z)).eq_or_lt with hzero | hp
  · rw [← hzero, zero_mul]
    exact mul_nonneg (h.nonneg _) (h.nonneg _)
  have hbz := add_lt_add_right hz b
  have hyz := add_lt_add_right hz y
  simp only [add_zero] at hbz hyz
  have hby := add_le_add_left hy z
  have h₁ := hb.trans hy
  have h₂ := hb.trans hbz.le
  have h₃ := h₁.trans hyz.le
  have ha := hp.trans_le (h.antitoneOn hb h₃ (hy.trans hyz.le))
  have hc := hp.trans_le (h.antitoneOn h₁ h₃ hyz.le)
  have hd := hp.trans_le (h.antitoneOn h₂ h₃ hby)
  have hlo := h.logConcave.antitoneOn_slope_gt ha
    ⟨hd, hbz⟩ ⟨hp, hy.trans_lt hyz⟩ hby
  have hhi := h.logConcave.antitoneOn_slope_lt hp
    ⟨ha, hy.trans_lt hyz⟩ ⟨hc, hyz⟩ hy
  rw [slope_comm _ _ y, slope_comm _ _ b] at hhi
  have he := hhi.trans hlo
  simp only [slope_def_field, add_sub_cancel_left, div_le_div_iff_of_pos_right hz] at he
  rw [← Real.log_le_log_iff (mul_pos hp ha) (mul_pos hc hd),
    Real.log_mul hp.ne' ha.ne', Real.log_mul hc.ne' hd.ne']
  linarith

omit h in
private theorem tail_shift (f : ℝ → ℝ) (a : ℝ) :
    (∫ z in Ioi (0 : ℝ), f (a + z)) = tail f a := by
  unfold tail
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi a).indicator f) a]
  simp [indicator]

/-- Integrating submultiplicativity gives the lower CDF comparison. -/
theorem tail_mul_le (hb : 0 ≤ b) {y : ℝ} (hy : b ≤ y) :
    tail f y * f b ≤ f y * tail f b := by
  have hi := h.integrable
  have he := setIntegral_mono_on ((hi.comp_add_left y).mul_const (f b)).integrableOn
    ((hi.comp_add_left b).const_mul (f y)).integrableOn measurableSet_Ioi
    (fun _ hz => h.tail_submultiplicative hb hy hz)
  rwa [integral_mul_const, integral_const_mul, tail_shift, tail_shift] at he

/-- The conditional scale decreases as the threshold increases. -/
theorem tailScale_antitoneOn : AntitoneOn (tailScale f) {t | 0 ≤ t ∧ 0 < tail f t} := by
  intro b hb y hy hby
  exact (div_le_div_iff₀ (h.pos_of_tail hy.1 hy.2) (h.pos_of_tail hb.1 hb.2)).mpr
    ((h.tail_mul_le hb.1 hby).trans_eq (mul_comm _ _))

/-- `eqn:cdf` after cancellation of the rescaling of the excess variable. -/
theorem tail_cdf (hb : 0 ≤ b) (hs : 0 < tail f b) :
    ∀ y, b < y → 0 < f y →
      let G := 1 - tail f y / tail f b
      1 - G ≤ f y / f b ∧ f y / f b ≤ 1 - tailSlope f b * G := by
  intro y hy _
  have hp := h.pos_of_tail hb hs
  constructor
  · rw [sub_sub_cancel]
    exact (div_le_div_iff₀ hs hp).mpr (h.tail_mul_le hb hy.le)
  · unfold tailSlope tailScale
    field_simp
    linarith [h.integrated_tangent hb hs y hy]

end IsNoise

end UnifBest
