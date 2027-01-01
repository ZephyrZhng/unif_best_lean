module

public import UnifBest.Tail
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.CDF

/-!
# The entropy and the initial slope of a normalized tail

This file proves the logarithmic integral estimate in `eqn:slope` and
the resulting bound `eqn:initial` used to compare the moment derivatives.
-/

public section

open MeasureTheory Real Set

namespace UnifBest

/-- The last estimate in `eqn:slope`, by applying `z ≤ sinh z` to `-log √y`. -/
theorem neg_log_le_div_sqrt {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    -log y ≤ (1 - y) / √y := by
  have hs : 0 < √y := Real.sqrt_pos.2 hy
  have h := Real.self_le_sinh_iff.2
    (neg_nonneg.mpr (Real.log_nonpos hs.le (Real.sqrt_le_one.mpr hy')))
  rw [Real.sinh_neg, Real.sinh_log hs, Real.log_sqrt hy.le] at h
  field_simp at h ⊢
  nlinarith [Real.sq_sqrt hy.le]

/-- The exact integral from the probability integral transform. The formula
also holds at `q = 1`, since the integrable singularity is on a null set. -/
theorem slopeIntegral_eq {q : ℝ} (hq : q ≠ 0) :
    (∫ z in (0 : ℝ)..1, -log (1 - q * z)) = 1 + (1 - q) / q * log (1 - q) := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_mul log hq,
    smul_eq_mul, mul_zero, sub_zero, mul_one, integral_log, Real.log_one]
  field_simp
  ring

theorem slopeIntegral_one : (∫ z in (0 : ℝ)..1, -log (1 - z)) = 1 := by
  simp

/-- The lower bound in `eqn:slope`, including both limiting cases. -/
theorem slopeIntegral_lower {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1 - √(1 - q) ≤ ∫ z in (0 : ℝ)..1, -log (1 - q * z) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  rcases hq'.eq_or_lt with rfl | hq'
  · simp
  have hpos := sub_pos.mpr hq'
  have hs := Real.sqrt_pos.mpr hpos
  have h := neg_log_le_div_sqrt hpos (sub_le_self _ hq.le)
  rw [le_div_iff₀ hs] at h
  have hh := mul_le_mul_of_nonneg_right h hs.le
  rw [mul_assoc, ← sq, Real.sq_sqrt hpos.le] at hh
  rw [slopeIntegral_eq hq.ne']
  field_simp
  linarith

/-- `eqn:initial` from the integral sandwich in `eqn:slope`. -/
theorem initial_of_sandwich {x q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hlo : (∫ z in (0 : ℝ)..1, -log (1 - q * z)) ≤ x)
    (hhi : x ≤ ∫ z in (0 : ℝ)..1, -log (1 - z)) :
    0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ q ∧ q ≤ x * (2 - x) := by
  rw [slopeIntegral_one] at hhi
  have h := (slopeIntegral_lower hq hq').trans hlo
  refine ⟨(sub_nonneg.mpr (Real.sqrt_le_one.mpr (sub_le_self _ hq))).trans h, hhi, hq, ?_⟩
  have hs : 1 - x ≤ √(1 - q) := by linarith
  nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hhi) hs 2,
    Real.sq_sqrt (sub_nonneg.mpr hq')]


open ProbabilityTheory Filter

section ProbabilityIntegralTransform

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

private theorem cdf_continuous : Continuous (cdf μ) := by
  have hc (a : ℝ) : ContinuousOn (cdf μ) (Iic a) := by
    have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Iic a) μ :=
      (integrable_const _).integrableOn
    simpa only [setIntegral_const, smul_eq_mul, mul_one, funext (cdf_eq_real μ)]
      using h.continuousOn_Iic_primitive_Iic
  exact continuous_iff_continuousAt.mpr fun y =>
    (hc (y + 1)).continuousAt (Iic_mem_nhds (by linarith))

private theorem cdf_attains {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ t : ℝ, cdf μ t = u := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu')).exists
  exact intermediate_value_univ a b (cdf_continuous μ) ⟨le_of_lt ha, le_of_lt hb⟩

/-- Probability integral transform on the real line. The cdf can be flat
on intervals, so the upper estimate uses levels strictly above the target. -/
theorem cdf_map_uniform :
    μ.map (cdf μ) = volume.restrict (Ioc (0 : ℝ) 1) := by
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply (monotone_cdf μ).measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic, volume_Ioc, sub_zero]
  rcases lt_or_ge u 0 with hu | hu
  · have h : cdf μ ⁻¹' Iic u = ∅ := by
      ext x
      simp [hu.trans_le (cdf_nonneg μ x)]
    rw [h, measure_empty, ENNReal.ofReal_eq_zero.mpr (inf_le_right.trans hu.le)]
  rcases lt_or_ge u 1 with hu' | hu'
  · rw [inf_eq_right.mpr hu'.le]
    let A := cdf μ ⁻¹' Iic u
    apply le_antisymm
    · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hu]
      change μ.real A ≤ u
      by_contra! h
      obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hu' h)
      obtain ⟨t, ht⟩ := cdf_attains μ (hu.trans_lt hv) (lt_min_iff.mp hv').1
      have hsub : A ⊆ Iic t := by
        intro y hy
        have hy' : cdf μ y ≤ u := hy
        exact le_of_not_gt fun hty => (hy'.trans_lt hv).not_ge
          (ht ▸ monotone_cdf μ hty.le)
      rw [cdf_eq_real] at ht
      exact (lt_min_iff.mp hv').2.not_ge ((measureReal_mono hsub).trans ht.le)
    · rcases hu.eq_or_lt with rfl | hu
      · simp
      obtain ⟨t, ht⟩ := cdf_attains μ hu hu'
      rw [← ht, ofReal_cdf]
      exact measure_mono fun y hy => monotone_cdf μ hy
  · have h : cdf μ ⁻¹' Iic u = univ := by
      ext x
      simp [(cdf_le_one μ x).trans hu']
    rw [h, measure_univ, inf_eq_left.mpr hu', ENNReal.ofReal_one]

private theorem cdf_lt_one_ae : ∀ᵐ y ∂μ, cdf μ y < 1 := by
  have h : ∀ᵐ z ∂μ.map (cdf μ), z ≠ 1 := by
    rw [cdf_map_uniform μ]
    exact Measure.ae_ne _ 1
  filter_upwards [ae_of_ae_map (monotone_cdf μ).measurable.aemeasurable h] with y hy
  exact lt_of_le_of_ne (cdf_le_one μ y) hy

private theorem cdf_slope_le_one {q : ℝ} (h : ∀ᵐ y ∂μ, q * cdf μ y ≤ 1) : q ≤ 1 := by
  by_contra! hq
  have hp : 0 < q := zero_lt_one.trans hq
  have ht : ∀ᵐ z ∂μ.map (cdf μ), z ≤ 1 / q := by
    rw [ae_map_iff (monotone_cdf μ).measurable.aemeasurable measurableSet_Iic]
    filter_upwards [h] with y hy
    exact (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  rw [cdf_map_uniform μ, ae_iff] at ht
  have hs : {z : ℝ | ¬ z ≤ 1 / q} = Ioi (1 / q) := by ext; simp
  rw [hs, Measure.restrict_apply measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
    max_eq_right (by positivity), Real.volume_Ioc] at ht
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ((div_lt_iff₀ hp).2 (by simpa using hq)))).ne' ht

private theorem cdf_integral (φ : ℝ → ℝ) (hφ : Measurable φ) :
    (∫ y, φ (cdf μ y) ∂μ) = ∫ z in (0 : ℝ)..1, φ z := by
  rw [← integral_map (monotone_cdf μ).measurable.aemeasurable hφ.aestronglyMeasurable,
    cdf_map_uniform μ, intervalIntegral.integral_of_le zero_le_one]

/-- The upper comparison in `eqn:slope` is sharp for every nonatomic probability law. -/
theorem cdf_log_survival :
    (∫ y, -log (1 - cdf μ y) ∂μ) = 1 := by
  rw [cdf_integral μ (fun z => -log (1 - z)) (by fun_prop), slopeIntegral_one]

end ProbabilityIntegralTransform

/-- `eqn:slope` applied to a normalized likelihood `g` and its cdf bounds.
The extremal entropy characterizations are stated up to almost everywhere equality. -/
theorem initial_of_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {g : ℝ → ℝ} {q : ℝ} (hg : Measurable g) (hq : 0 ≤ q)
    (hbound : ∀ᵐ y ∂μ, 1 - cdf μ y ≤ g y ∧ g y ≤ 1 - q * cdf μ y) :
    let x := ∫ y, -log (g y) ∂μ
    Integrable (fun y => -log (g y)) μ ∧
    (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ q ∧ q ≤ x * (2 - x)) ∧
    (x = 0 ↔ ∀ᵐ y ∂μ, g y = 1) ∧
    (x = 1 ↔ ∀ᵐ y ∂μ, g y = 1 - cdf μ y) := by
  have hpos : ∀ᵐ y ∂μ, 0 < 1 - cdf μ y :=
    (cdf_lt_one_ae μ).mono fun _ hy => sub_pos.mpr hy
  have hq' : q ≤ 1 := by
    apply cdf_slope_le_one μ
    filter_upwards [hpos, hbound] with y hy hy'
    linarith [hy'.1, hy'.2]
  have hnn : ∀ᵐ y ∂μ, 0 ≤ -log (1 - q * cdf μ y) := by
    filter_upwards [hpos, hbound] with y hy hy'
    exact neg_nonneg.mpr (Real.log_nonpos ((hy.le.trans hy'.1).trans hy'.2)
      (sub_le_self _ (mul_nonneg hq (cdf_nonneg μ y))))
  have hlo : ∀ᵐ y ∂μ, -log (1 - q * cdf μ y) ≤ -log (g y) := by
    filter_upwards [hpos, hbound] with y hy hy'
    exact neg_le_neg (Real.log_le_log (hy.trans_le hy'.1) hy'.2)
  have hhi : ∀ᵐ y ∂μ, -log (g y) ≤ -log (1 - cdf μ y) := by
    filter_upwards [hpos, hbound] with y hy hy'
    exact neg_le_neg (Real.log_le_log hy hy'.1)
  have hnn' : ∀ᵐ y ∂μ, 0 ≤ -log (g y) := by
    filter_upwards [hnn, hlo] with y hy hy' using hy.trans hy'
  have hi : Integrable (fun y => -log (1 - cdf μ y)) μ := by
    by_contra hn
    exact one_ne_zero ((cdf_log_survival μ).symm.trans (integral_undef hn))
  have hi' : Integrable (fun y => -log (g y)) μ :=
    hi.mono_nonneg hg.log.neg.aestronglyMeasurable hnn' hhi
  have hm := (monotone_cdf μ).measurable
  have hi'' : Integrable (fun y => -log (1 - q * cdf μ y)) μ :=
    hi'.mono_nonneg (by apply Measurable.aestronglyMeasurable; fun_prop) hnn hlo
  refine ⟨hi', initial_of_sandwich hq hq' ?_ ?_, ?_, ?_⟩
  · rw [← cdf_integral μ (fun z => -log (1 - q * z)) (by fun_prop)]
    exact integral_mono_ae hi'' hi' hlo
  · rw [← cdf_integral μ (fun z => -log (1 - z)) (by fun_prop)]
    exact integral_mono_ae hi' hi hhi
  · rw [integral_eq_zero_iff_of_nonneg_ae hnn' hi']
    constructor
    · intro he
      filter_upwards [he, hpos, hbound] with y hy hy' hy''
      exact Real.log_injOn_pos (hy'.trans_le hy''.1) zero_lt_one
        ((neg_eq_zero.mp hy).trans Real.log_one.symm)
    · intro he
      filter_upwards [he] with y hy
      simp [hy]
  · constructor
    · intro he
      have hz : (∫ y, -log (1 - cdf μ y) - -log (g y) ∂μ) = 0 := by
        rw [integral_sub hi hi', cdf_log_survival, he, sub_self]
      have hsub : ∀ᵐ y ∂μ, 0 ≤ -log (1 - cdf μ y) - -log (g y) :=
        hhi.mono fun _ hy => sub_nonneg.mpr hy
      have hae := (integral_eq_zero_iff_of_nonneg_ae hsub (hi.sub hi')).mp hz
      filter_upwards [hae, hpos, hbound] with y hy hy' hy''
      exact Real.log_injOn_pos (hy'.trans_le hy''.1) hy'
        (neg_injective (sub_eq_zero.mp hy).symm)
    · intro he
      rw [← cdf_log_survival μ]
      exact integral_congr_ae (he.mono fun y hy => by simp only [hy])

/-- Integrating the negative log of the normalized density under the conditional
law gives `tailEntropy f b`. It also gives integrability of the entropy integrand. -/
private theorem conditional_entropy {f : ℝ → ℝ} {b : ℝ}
    (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) (hi : IntegrableOn f (Ioi b))
    (hb : 0 < f b) (hs : 0 < tail f b)
    (hint : Integrable (fun y => -log (f y / f b))
      ((volume.restrict (Ioi b)).withDensity fun y => ENNReal.ofReal (f y / tail f b))) :
    (∫ y, -log (f y / f b) ∂(volume.restrict (Ioi b)).withDensity
      (fun y => ENNReal.ofReal (f y / tail f b))) = tailEntropy f b ∧
    IntegrableOn (fun y => f y * log (f y)) (Ioi b) := by
  have hm := (hf.div_const (tail f b)).ennreal_ofReal
  have ht : ∀ᵐ y ∂volume.restrict (Ioi b), ENNReal.ofReal (f y / tail f b) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he (y : ℝ) : (ENNReal.ofReal (f y / tail f b)).toReal • -log (f y / f b) =
      f y / tail f b * log (f b) - f y * log (f y) / tail f b := by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (hn y) hs.le)]
    by_cases hy : f y = 0
    · simp [hy]
    rw [Real.log_div hy hb.ne']
    ring
  rw [integrable_withDensity_iff_integrable_smul' hm ht] at hint
  rw [integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [he] at hint ⊢
  have hi' := (hi.integrable.div_const (tail f b)).mul_const (log (f b))
  have hlog : Integrable (fun y => f y * log (f y) / tail f b)
      (volume.restrict (Ioi b)) := by
    apply (hi'.sub hint).congr
    filter_upwards with y
    simp
  constructor
  · rw [integral_sub hi' hlog, integral_mul_const, integral_div, integral_div]
    change tail f b / tail f b * _ - _ = _
    rw [div_self hs.ne', one_mul]
    rfl
  · apply (hlog.mul_const (tail f b)).congr
    filter_upwards with y
    exact div_mul_cancel₀ _ hs.ne'

/-- From `eqn:cdf` to `eqn:initial` for the original, unscaled variable.
Both extremal conditions are a.e. on the positive-density part of the tail. -/
theorem tailEntropy_of_cdf {f : ℝ → ℝ} {b q : ℝ}
    (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) (hi : IntegrableOn f (Ioi b))
    (hb : 0 < f b) (hs : 0 < tail f b) (hq : 0 ≤ q)
    (hbound : ∀ y, b < y → 0 < f y →
      let G := 1 - tail f y / tail f b
      1 - G ≤ f y / f b ∧ f y / f b ≤ 1 - q * G) :
    (0 ≤ tailEntropy f b ∧ tailEntropy f b ≤ 1 ∧ 0 ≤ q ∧
      q ≤ tailEntropy f b * (2 - tailEntropy f b)) ∧
    (tailEntropy f b = 0 ↔ ∀ᵐ y ∂volume.restrict (Ioi b), 0 < f y → f y = f b) ∧
    (tailEntropy f b = 1 ↔ ∀ᵐ y ∂volume.restrict (Ioi b),
      0 < f y → f y / f b = tail f y / tail f b) ∧
    IntegrableOn (fun y => f y * log (f y)) (Ioi b) := by
  let μ := (volume.restrict (Ioi b)).withDensity fun y => ENNReal.ofReal (f y / tail f b)
  have hnn : ∀ y, 0 ≤ f y / tail f b := fun y => div_nonneg (hn y) hs.le
  have hm := (hf.div_const (tail f b)).ennreal_ofReal
  have : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.integrable.div_const (tail f b))
        (ae_of_all _ hnn), integral_div, ENNReal.ofReal_eq_one]
    exact div_self hs.ne'
  have : NullSingletonClass μ :=
    ⟨fun y => withDensity_absolutelyContinuous _ _ (measure_singleton y)⟩
  have hc (y : ℝ) (hy : b < y) : cdf μ y = 1 - tail f y / tail f b := by
    rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      measureReal_def]
    unfold μ
    rw [withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hy.le),
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn)
        (hf.div_const _).aestronglyMeasurable, integral_div]
    rfl
  have hae (p : ℝ → Prop) : (∀ᵐ y ∂μ, p y) ↔
      ∀ᵐ y ∂volume.restrict (Ioi b), 0 < f y → p y := by
    unfold μ
    rw [ae_withDensity_iff hm]
    simp only [ENNReal.ofReal_ne_zero_iff, div_pos_iff_of_pos_right hs]
  have h : ∀ᵐ y ∂μ, 1 - cdf μ y ≤ f y / f b ∧ f y / f b ≤ 1 - q * cdf μ y := by
    rw [hae]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy hf'
    rw [hc y hy]
    exact hbound y hy hf'
  obtain ⟨hint, hinit, hzero, hone⟩ := initial_of_cdf (hf.div_const _) hq h
  obtain ⟨hx, hlog⟩ := conditional_entropy hf hn hi hb hs hint
  rw [hx] at hinit hzero hone
  refine ⟨hinit, ?_, ?_, hlog⟩
  · rw [hzero, hae]
    simp only [div_eq_one_iff_eq hb.ne']
  · rw [hone, hae]
    apply eventually_congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [hc y hy, sub_sub_cancel]

end UnifBest
