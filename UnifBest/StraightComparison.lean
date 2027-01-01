module

public import UnifBest.StraightTail
public import UnifBest.Peak
public import UnifBest.ScaleCapacity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Classifying affine log-densities after the plateau

An affine log-density on the interior of the decreasing tail extends to
the end of the plateau by continuity. We take the limiting value at a
finite support endpoint and then recover the parameters of (30)–(31)
from the mass of the tail. Scaling transfers the reduced comparison to
the original variance.
-/

public section

open MeasureTheory Real Filter Set
open scoped Topology

namespace UnifBest

variable {v l d a c γ : ℝ} {f : ℝ → ℝ}

namespace Straight

private theorem base_point (h : IsNoise v f) (hs : StraightTail f)
    (ha : 0 ≤ a) (ht : 0 < tail f a) (hlt : ∀ x, a < x → f x < f 0)
    {y z w : ℝ} (hay : a < y) (hyz : y < z) (hzw : z < w) (hw : 0 < f w) :
    (log (f y) - log (f a)) * (z - a) = (log (f z) - log (f a)) * (y - a) := by
  have hc := ((h.continuousAt (h.interior_of_tail ha ht)).log
    (h.pos_of_tail ha ht).ne').tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] a) (𝓝 a) := nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    (((tendsto_const_nhds (x := log (f y))).sub hc).mul
      ((tendsto_const_nhds (x := z)).sub hid))
    (((tendsto_const_nhds (x := log (f z))).sub hc).mul
      ((tendsto_const_nhds (x := y)).sub hid)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hay)]
    with x hx hxy
  exact hs x y z w (ha.trans (le_of_lt hx)) hxy hyz hzw (hlt x hx) hw

/-- The slope is determined by the value at any one interior point
strictly beyond the plateau. -/
private theorem tail_formula (h : IsNoise v f) (hs : StraightTail f)
    (ha : 0 ≤ a) (hfa : f a = 1 / 2) (ht : 0 < tail f a)
    (hlt : ∀ x, a < x → f x < f a) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ z : ℝ, a ≤ z → (∃ w, z < w ∧ 0 < f w) →
      2 * f z = exp (-γ * (z - a)) := by
  obtain ⟨w, hw, hfw⟩ := tail_exists_gt ht
  obtain ⟨y, hay, hyw⟩ := exists_between hw
  have hy := ha.trans hay.le
  have hfy := hfw.trans_le (h.antitoneOn hy (hy.trans hyw.le) hyw.le)
  have hlog := log_lt_log hfy (hlt y hay)
  have hden := sub_pos.mpr hay
  have hb := fun x hx => (hlt x hx).trans_le (h.le_zero a)
  let γ := (log (f a) - log (f y)) / (y - a)
  refine ⟨γ, div_pos (sub_pos.mpr hlog) hden, ?_⟩
  rintro z haz ⟨u, hzu, hfu⟩
  have hz := ha.trans haz
  have hfz := hfu.trans_le (h.antitoneOn hz (hz.trans hzu.le) hzu.le)
  have he : (log (f y) - log (f a)) * (z - a) =
      (log (f z) - log (f a)) * (y - a) := by
    rcases haz.eq_or_lt with rfl | haz
    · ring
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact base_point h hs ha ht hb hay hyz hzu hfu
    · rfl
    · exact (base_point h hs ha ht hb haz hzy hyw hfw).symm
  have hd : -γ * (z - a) = log (f z) - log (f a) := by
    unfold γ
    field_simp
    linarith only [he]
  rw [hd, exp_sub, exp_log hfz, exp_log (h.pos_of_tail ha ht), hfa]
  ring

private theorem exp_tail_integral (hγ : 0 < γ) (a c : ℝ) :
    (∫ z in Ioi c, exp (-γ * (z - a))) = exp (-γ * (c - a)) / γ := by
  simp_rw [mul_sub, exp_sub]
  rw [integral_div, integral_exp_mul_Ioi (neg_lt_zero.mpr hγ)]
  ring

private theorem exp_interval (hγ : 0 < γ) (hac : a ≤ c) :
    (∫ z in Ioc a c, exp (-γ * (z - a))) = (1 - exp (-γ * (c - a))) / γ := by
  have hi : IntegrableOn (fun z => exp (-γ * (z - a))) (Ioi a) := by
    simp_rw [mul_sub, exp_sub]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) a).integrable.div_const _
  rw [← intervalIntegral.integral_of_le hac, ← intervalIntegral.integral_Ioi_sub_Ioi hi hac,
    exp_tail_integral hγ, exp_tail_integral hγ, sub_self, mul_zero, exp_zero, sub_div]

private noncomputable def capped (a c γ z : ℝ) : ℝ :=
  if |z| ≤ c then exp (-γ * max (|z| - a) 0) / 2 else 0

private theorem capped_concave (a c : ℝ) (hγ : 0 < γ) :
    ConcaveOn ℝ {x | 0 < capped a c γ x} (fun x => log (capped a c γ x)) := by
  have he : {x | 0 < capped a c γ x} = Icc (-c) c := by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, ← abs_le]
    by_cases hx : |x| ≤ c
    · simp only [capped, hx, ite_true, iff_true]
      positivity
    · simp [capped, hx]
  rw [he]
  have hc := convex_Icc (𝕜 := ℝ) (-c) c
  have hh := ((convexOn_norm hc).sub (concaveOn_const a hc)).sup (convexOn_const 0 hc)
  refine (((hh.smul hγ.le).neg).sub (convexOn_const (log 2) hc)).congr ?_
  intro z hz
  simp only [capped, ite_eq_left (abs_le.mpr hz), log_div (exp_pos _).ne'
    (by norm_num : (2 : ℝ) ≠ 0), log_exp, Pi.sub_apply, Pi.neg_apply, norm_eq_abs, smul_eq_mul,
    Pi.sup_apply, neg_mul]

private theorem capped_law (h : IsNoise v f) (ha : 0 ≤ a) (hfa : f a = f 0)
    (hhalf : f 0 = 1 / 2) (hu : ∀ z, c < z → f z = 0)
    (he : ∀ z, a ≤ z → z < c → 2 * f z = exp (-γ * (z - a))) :
    law (capped a c γ) = law f := by
  apply withDensity_congr_ae
  filter_upwards [Measure.ae_ne volume c, Measure.ae_ne volume (-c)] with z hz hz'
  have hne : |z| ≠ c := by
    rcases le_total 0 z with hz₀ | hz₀
    · rwa [abs_of_nonneg hz₀]
    · rw [abs_of_nonpos hz₀]
      exact fun heq => hz' (by linarith only [heq])
  apply congrArg ENNReal.ofReal
  rw [capped, ← h.abs_eq z]
  rcases lt_or_gt_of_ne hne with hzc | hcz
  · rw [ite_eq_left hzc.le]
    rcases le_total a |z| with haz | hza
    · rw [max_eq_left (sub_nonneg.mpr haz), ← he _ haz hzc]
      ring
    · have hpeak : f |z| = f 0 :=
        le_antisymm (h.le_zero _) (hfa ▸ h.antitoneOn (abs_nonneg z) ha hza)
      rw [max_eq_right (sub_nonpos.mpr hza), mul_zero, exp_zero, hpeak, hhalf]
  · rw [ite_eq_right hcz.not_ge, hu _ hcz]

private theorem capped_noise (h : IsNoise v f) (a c : ℝ) (hγ : 0 < γ)
    (he : law (capped a c γ) = law f) :
    IsNoise v (capped a c γ) := by
  refine ⟨?_, ?_, he.symm ▸ h.probability, ?_, capped_concave a c hγ,
    he.symm ▸ h.finitePower, ?_⟩
  · unfold capped
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const
  · intro x
    unfold capped
    split <;> positivity
  · intro x
    simp [capped]
  · rw [he, h.secondMoment]

private theorem capped_mass (h : IsNoise v f) (ha : 0 ≤ a) (hac : a < c) (hfa : f a = f 0)
    (hhalf : f 0 = 1 / 2) (hγ : 0 < γ) (hu : ∀ z, c < z → f z = 0)
    (he : ∀ z, a ≤ z → z < c → 2 * f z = exp (-γ * (z - a))) :
    γ * (1 - a) = 1 - exp (-(γ * (c - a))) := by
  have hi : (∫ z in Ioi a, 2 * f z) = (∫ z in Ioc a c, exp (-γ * (z - a))) := by
    rw [← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi, Measure.ae_ne (volume.restrict (Ioi a)) c]
      with z hz hz'
    rcases lt_or_gt_of_ne hz' with hzc | hcz
    · rw [indicator_of_mem (mem_Iic.mpr hzc.le)]
      exact he z (le_of_lt hz) hzc
    · rw [indicator_of_notMem (mt mem_Iic.mp hcz.not_ge), hu _ hcz, mul_zero]
  rw [integral_const_mul, exp_interval hγ hac.le,
    ← show tail f a = ∫ z in Ioi a, f z from rfl, h.plateau_mass hhalf ha hfa,
    eq_div_iff hγ.ne'] at hi
  rw [mul_comm γ, ← neg_mul]
  exact hi

private theorem capped_form (ha : 0 ≤ a) (ha' : a < 1) (hac : a < c) (hγ : 0 < γ)
    (hm : γ * (1 - a) = 1 - exp (-(γ * (c - a)))) :
    ExponentialTail (capped a c γ) (1 - a) (γ * (1 - a)) := by
  have ht := sub_pos.mpr ha'
  refine Or.inl ⟨γ * (c - a), mul_pos hγ (sub_pos.mpr hac), hm, ?_⟩
  rw [sub_sub_cancel]
  intro z hz
  have hc : a + (1 - a) * (γ * (c - a)) / (γ * (1 - a)) = c := by field_simp; ring
  rw [capped, hc, abs_of_nonneg (ha.trans hz), max_eq_left (sub_nonneg.mpr hz),
    mul_div_cancel_right₀ _ ht.ne']
  split <;> ring

private theorem full_mass (h : IsNoise v f) (ha : 0 ≤ a) (hfa : f a = f 0)
    (hhalf : f 0 = 1 / 2) (hγ : 0 < γ)
    (he : ∀ z, a ≤ z → 2 * f z = exp (-γ * (z - a))) :
    γ * (1 - a) = 1 := by
  have hi : (∫ z in Ioi a, 2 * f z) = (∫ z in Ioi a, exp (-γ * (z - a))) :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz => he z (le_of_lt hz)
  rw [integral_const_mul, exp_tail_integral hγ, sub_self, mul_zero, exp_zero,
    ← show tail f a = ∫ z in Ioi a, f z from rfl, h.plateau_mass hhalf ha hfa,
    eq_div_iff hγ.ne'] at hi
  rwa [mul_comm γ]

end Straight

open Straight in
/-- A nonuniform straight tail at peak one half has the exact form (30)–(31)
after at most a change in the density at the two endpoints of its support. -/
theorem IsNoise.straight_representation (h : IsNoise v f) (hhalf : f 0 = 1 / 2)
    (hs : StraightTail f) (hne : law f ≠ uniformLaw 1) :
    ∃ (g : ℝ → ℝ) (t p : ℝ), law g = law f ∧ IsNoise v g ∧ g 0 = 1 / 2 ∧
      0 < t ∧ t ≤ 1 ∧ ExponentialTail g t p := by
  let a := plateauRadius f
  obtain ⟨ha, ha', hfa, ht, hlt⟩ := h.plateauRadius_spec hhalf hne
  obtain ⟨γ, hγ, hform⟩ := tail_formula h hs ha (hfa.trans hhalf) ht
    (by rw [hfa]; exact hlt)
  have ht₀ : 0 < 1 - a := sub_pos.mpr ha'
  have ht₁ : 1 - a ≤ 1 := sub_le_self _ ha
  by_cases hbd : BddAbove {x | 0 < f x}
  · let c := sSup {x | 0 < f x}
    obtain ⟨w, haw, hw⟩ := tail_exists_gt ht
    have hac : a < c := haw.trans_le (le_csSup hbd hw)
    have hu (z : ℝ) (hz : c < z) : f z = 0 :=
      le_antisymm (le_of_not_gt fun hp => hz.not_ge (le_csSup hbd hp)) (h.nonneg z)
    have he (z : ℝ) (hz : a ≤ z) (hz' : z < c) : 2 * f z = exp (-γ * (z - a)) := by
      obtain ⟨x, hx, hzx⟩ := exists_lt_of_lt_csSup (s := {x | 0 < f x}) ⟨w, hw⟩ hz'
      exact hform _ hz ⟨x, hzx, hx⟩
    have heq := capped_law h ha hfa hhalf hu he
    have hm := capped_mass h ha hac hfa hhalf hγ hu he
    refine ⟨capped a c γ, 1 - a, γ * (1 - a), heq, capped_noise h a c hγ heq, ?_,
      ht₀, ht₁, capped_form ha ha' hac hγ hm⟩
    rw [capped, abs_zero, ite_eq_left (ha.trans hac.le), max_eq_right (sub_nonpos.mpr ha),
      mul_zero, exp_zero]
  · have he (z : ℝ) (hz : a ≤ z) : 2 * f z = exp (-γ * (z - a)) := by
      obtain ⟨w, hw, hzw⟩ := not_bddAbove_iff.mp hbd z
      exact hform _ hz ⟨w, hzw, hw⟩
    have hm : γ = 1 / (1 - a) :=
      (eq_div_iff ht₀.ne').mpr (full_mass h ha hfa hhalf hγ he)
    refine ⟨f, 1 - a, 1, rfl, h, hhalf, ht₀, ht₁, Or.inr ⟨rfl, ?_⟩⟩
    rw [sub_sub_cancel, ← hm]
    exact he

/-- The second-moment parameter scales by the dilation of the random variable. -/
theorem IsNoise.dilate (h : IsNoise v f) (hd : 0 < d) :
    IsNoise (d * v) (fun x => f (x / d) / d) := by
  have hmap : law (fun x => f (x / d) / d) = (law f).map (d * ·) :=
    law_scale_of_ae hd (ae_of_all _ fun _ => rfl)
  have hm : Measurable (d * ·) := by fun_prop
  have hpos (x : ℝ) : 0 < f (x / d) / d ↔ 0 < f (x / d) := div_pos_iff_of_pos_right hd
  have hc : Convex ℝ {x | 0 < f (x / d) / d} := by
    intro x hx y hy a b ha hb hab
    apply (hpos _).mpr
    rw [add_div, smul_div_assoc, smul_div_assoc]
    exact h.logConcave.1 ((hpos _).mp hx) ((hpos _).mp hy) ha hb hab
  refine ⟨(h.measurable.comp (measurable_id'.div_const d)).div_const d,
    fun x => div_nonneg (h.nonneg _) hd.le, ?_, ?_, ⟨hc, ?_⟩, ?_, ?_⟩
  · have := h.probability
    constructor
    rw [hmap, Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  · intro x
    rw [neg_div, ← h.symmetric]
  · intro x hx y hy a b ha hb hab
    have hx' := (hpos _).mp hx
    have hy' := (hpos _).mp hy
    have hxy := (hpos _).mp (hc hx hy ha hb hab)
    have hle := h.logConcave.2 hx' hy' ha hb hab
    dsimp only
    rw [log_div hx'.ne' hd.ne', log_div hy'.ne' hd.ne', log_div hxy.ne' hd.ne',
      add_div, smul_div_assoc, smul_div_assoc]
    simp only [smul_eq_mul] at hle ⊢
    linarith only [hle, congrArg (fun z => z * log d) hab]
  · rw [hmap, integrable_map_measure (by fun_prop) hm.aemeasurable]
    simpa only [Function.comp_def, mul_pow] using h.finitePower.const_mul (d ^ 2)
  · rw [hmap, integral_map hm.aemeasurable (by fun_prop)]
    simp only [mul_pow, integral_const_mul, h.secondMoment, mul_div_assoc]

/-- Rescaling preserves the affine-log test since the logarithmic
normalization constant cancels from each difference. -/
theorem StraightTail.dilate (hs : StraightTail f) (h : IsNoise v f) (hd : 0 < d) :
    StraightTail (fun x => f (x / d) / d) := by
  intro x y z w hx hxy hyz hzw hx' hw
  dsimp only at hx' hw ⊢
  rw [zero_div, div_lt_div_iff_of_pos_right hd] at hx'
  rw [div_pos_iff_of_pos_right hd] at hw
  have hpos (u : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) : 0 < f (u / d) :=
    hw.trans_le (h.antitoneOn (div_nonneg hu hd.le)
      (div_nonneg (hu.trans huw) hd.le) (div_le_div_of_nonneg_right huw hd.le))
  have hy := hx.trans hxy.le
  have hz := hy.trans hyz.le
  have he := hs (x / d) (y / d) (z / d) (w / d) (div_nonneg hx hd.le)
    ((div_lt_div_iff_of_pos_right hd).mpr hxy) ((div_lt_div_iff_of_pos_right hd).mpr hyz)
    ((div_lt_div_iff_of_pos_right hd).mpr hzw) hx' hw
  rw [log_div (hpos x hx (hxy.trans (hyz.trans hzw)).le).ne' hd.ne',
    log_div (hpos y hy (hyz.trans hzw).le).ne' hd.ne', log_div (hpos z hz hzw.le).ne' hd.ne']
  field_simp at he
  linarith only [he]

theorem uniformLaw_map_mul (hd : 0 < d) (v : ℝ) :
    (uniformLaw v).map (d * ·) = uniformLaw (d * v) := by
  rw [← law_uniformDensity, ← law_uniformDensity]
  symm
  apply law_scale_of_ae hd
  refine ae_of_all _ fun x => ?_
  simp only [uniformDensity, abs_div, abs_of_pos hd, div_le_iff₀ hd, mul_comm v d]
  split
  · ring
  · rw [zero_div]

private theorem nonuniform_dilate (h : IsNoise v f) (hv : 0 < v) (hd : 0 < d)
    (hne : law f ≠ uniformLaw v) :
    law (fun x => f (x / d) / d) ≠ uniformLaw 1 := by
  intro he
  have hm := (h.dilate hd).secondMoment
  have hu := (uniformDensity_isNoise one_pos).secondMoment
  rw [law_uniformDensity] at hu
  rw [he, hu] at hm
  have heq : d * v = 1 :=
    (pow_left_inj₀ (mul_pos hd hv).le zero_le_one (show (2 : ℕ) ≠ 0 by decide)).mp
      (by linarith only [hm])
  have hemb : MeasurableEmbedding (d * ·) := (MeasurableEquiv.mulLeft₀ d hd.ne').measurableEmbedding
  apply hne
  apply hemb.map_injective
  rw [uniformLaw_map_mul hd, heq, ← he]
  exact (law_scale_of_ae hd (ae_of_all _ fun _ => rfl)).symm

/-- Every nonuniform straight tail is, up to dilation of the law, in the
normalized family used in the reduced comparison. -/
theorem IsNoise.straight_scaled_representation (h : IsNoise v f) (hv : 0 < v)
    (hs : StraightTail f) (hne : law f ≠ uniformLaw v) :
    ∃ (d : ℝ) (g : ℝ → ℝ) (t p : ℝ), 0 < d ∧ law g = (law f).map (d * ·) ∧
      IsNoise (d * v) g ∧ g 0 = 1 / 2 ∧ 0 < t ∧ t ≤ 1 ∧ ExponentialTail g t p := by
  let d := 2 * f 0
  have hd : 0 < d := mul_pos two_pos h.pos_zero
  have hh : f (0 / d) / d = 1 / 2 := by
    have hf := h.pos_zero
    unfold d
    rw [zero_div]
    field_simp
  obtain ⟨g, t, p, he, hg, hg₀, ht, ht', hform⟩ :=
    (h.dilate hd).straight_representation hh (hs.dilate h hd) (nonuniform_dilate h hv hd hne)
  exact ⟨d, g, t, p, hd, he.trans (law_scale_of_ae hd (ae_of_all _ fun _ => rfl)),
    hg, hg₀, ht, ht', hform⟩

/-- The strict comparison for the affine-log alternative of Lemma 4. -/
theorem IsNoise.straight_comparison (h : IsNoise v f) (hv : 0 < v) (hl : 0 < l)
    (hs : StraightTail f) (hne : law f ≠ uniformLaw v) (hr : ReducedComparison) :
    penalizedCapacity l (law f) < uniformJ (l * v ^ 2) := by
  obtain ⟨d, g, t, p, hd, he, hg, hg₀, ht, ht', hform⟩ :=
    h.straight_scaled_representation hv hs hne
  have hu := hr (l / d ^ 2) (d * v) (by positivity) (mul_pos hd hv) g hg hg₀ t p ht ht' hform
  let := h.probability
  rw [he, UnifBest.penalizedCapacity_scale _ _ hd, mul_div_cancel₀ _ (pow_pos hd 2).ne',
    mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hd 2).ne'] at hu
  exact hu

end UnifBest
