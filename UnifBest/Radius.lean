module

public import UnifBest.TailMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The lengths of the superlevel sets

For a density with peak `1 / 2`, sample the relative height `r` uniformly on
`(0,1)`. The superlevel set at height `r / 2` has half-length `radius f r`.
We prove the layer cake formula (18) for nonnegative measurable tests and
recover the first three moments (19), including integrability.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace UnifBest

/-- Half-length of the superlevel set at height `r / 2`. -/
noncomputable def radius (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  volume.real {z | 0 < z ∧ r < 2 * f z}

theorem radius_nonneg (f : ℝ → ℝ) (r : ℝ) : 0 ≤ radius f r :=
  ENNReal.toReal_nonneg

/-- The relative level is sampled with unit total mass. -/
theorem level_probability : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
  constructor
  simp

namespace IsNoise

variable {v : ℝ} {f : ℝ → ℝ} {r : ℝ} (h : IsNoise v f)
include h

theorem measurable_radius : Measurable (radius f) := by
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.1 < 2 * f p.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_fst ((h.measurable.comp measurable_snd).const_mul 2))
  exact (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal

/-- The superlevel set has finite length at any positive height. -/
theorem radius_finite (hr : 0 < r) : volume {z | 0 < z ∧ r < 2 * f z} < ⊤ :=
  lt_of_le_of_lt (measure_mono fun _ hz => hz.2) ((h.integrable.const_mul 2).measure_gt_lt_top hr)

theorem radius_antitone : AntitoneOn (radius f) (Ioi 0) := by
  intro a ha b _ hab
  exact measureReal_mono (fun _ hz => ⟨hz.1, hab.trans_lt hz.2⟩) (h.radius_finite ha).ne

theorem le_radius {z : ℝ} (hz : 0 ≤ z) (hr : 0 < r) (hs : r < 2 * f z) : z ≤ radius f r := by
  have hsub : Ioc 0 z ⊆ {y | 0 < y ∧ r < 2 * f y} := by
    intro y hy
    exact ⟨hy.1, hs.trans_le (mul_le_mul_of_nonneg_left
      (h.antitoneOn hy.1.le hz hy.2) two_pos.le)⟩
  simpa only [radius, Real.volume_real_Ioc_of_le hz, sub_zero] using
    measureReal_mono hsub (h.radius_finite hr).ne

/-- Given any positive relative height, the only possible ambiguity in the
superlevel interval lies at its two endpoints. -/
theorem superlevel_ae_radius (hr : 0 < r) :
    {z | r < 2 * f z} =ᵐ[volume] Icc (-radius f r) (radius f r) := by
  filter_upwards [Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))
    (a := -radius f r) (b := radius f r)] with z hz
  rw [← h.abs_eq z]
  constructor
  · exact fun hs => abs_le.mp (h.le_radius (abs_nonneg z) hr hs)
  · intro hs
    have hlt : |z| < radius f r := abs_lt.mpr (hz.mpr hs)
    by_contra! hle
    have hsub : {y | 0 < y ∧ r < 2 * f y} ⊆ Ioc 0 |z| := by
      intro y hy
      refine ⟨hy.1, le_of_not_gt fun hzy => ?_⟩
      exact hy.2.not_ge ((mul_le_mul_of_nonneg_left
        (h.antitoneOn (abs_nonneg z) hy.1.le hzy.le) two_pos.le).trans hle)
    apply hlt.not_ge
    simpa only [radius, Real.volume_real_Ioc_of_le (abs_nonneg z), sub_zero] using
      (measureReal_mono (μ := volume) hsub)

private theorem relativeLevel_inter (hhalf : f 0 = 1 / 2) (z : ℝ) :
    Iio (2 * f z) ∩ Ioo 0 1 = Ioo 0 (2 * f z) := by
  ext r
  have : 2 * f z ≤ 1 := by linarith [h.le_zero z]
  exact ⟨fun hr => ⟨hr.2.1, hr.1⟩, fun hr => ⟨hr.2, hr.1, hr.2.trans_le this⟩⟩

/-- Survival function form of the layer cake identity. Switching the two
a.e. quantifiers preserves the convention of strict superlevels. -/
theorem radius_survival (hhalf : f 0 = 1 / 2) :
    ∀ᵐ z ∂volume, 2 * f z =
      (volume.restrict (Ioo (0 : ℝ) 1)).real {r | |z| < radius f r} := by
  have he : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ z ∂volume,
      r < 2 * f z ↔ |z| < radius f r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    filter_upwards [(h.superlevel_ae_radius hr.1).trans Ioo_ae_eq_Icc.symm] with z hz
    exact hz.trans abs_lt.symm
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 < 2 * f p.2 ↔ |p.2| < radius f p.1} :=
    (measurableSet_lt measurable_fst ((h.measurable.comp measurable_snd).const_mul 2)).iff
      (measurableSet_lt (by fun_prop) (h.measurable_radius.comp measurable_fst))
  filter_upwards [(Measure.ae_ae_comm (p := fun r z => r < 2 * f z ↔ |z| < radius f r)
    hm).mp he] with z hz
  have hz' : Iio (2 * f z) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] {r | |z| < radius f r} := hz
  rw [← measureReal_congr hz', measureReal_restrict_apply measurableSet_Iio,
    h.relativeLevel_inter hhalf z,
    Real.volume_real_Ioo_of_le (mul_nonneg two_pos.le (h.nonneg z)), sub_zero]

/-- Equation (18) in extended nonnegative integrals. -/
theorem lintegral_radius (hhalf : f 0 = 1 / 2) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ z, ψ z ∂law f) =
      (∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ z in Icc (-radius f r) (radius f r), ψ z) / 2 := by
  let g := fun z r : ℝ => if r < 2 * f z then ψ z else 0
  have hg : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_lt measurable_snd
      ((h.measurable.comp measurable_fst).const_mul 2)) (hψ.comp measurable_fst) measurable_const
  have hz (z : ℝ) : (∫⁻ r in Ioo (0 : ℝ) 1, g z r) =
      2 * (ENNReal.ofReal (f z) * ψ z) := by
    change (∫⁻ r in Ioo (0 : ℝ) 1, (Iio (2 * f z)).indicator (fun _ => ψ z) r) = _
    rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      h.relativeLevel_inter hhalf z, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat,
      mul_comm, mul_assoc]
  rw [ENNReal.eq_div_iff (by norm_num) (by simp), law,
    lintegral_withDensity_eq_lintegral_mul _ h.measurable.ennreal_ofReal hψ,
    ← lintegral_const_mul' _ _ (by simp)]
  simp only [Pi.mul_apply, ← hz]
  rw [lintegral_lintegral_swap hg.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hm := measurableSet_lt (measurable_const (a := r)) (h.measurable.const_mul 2)
  change (∫⁻ z, {z | r < 2 * f z}.indicator ψ z) = _
  rw [lintegral_indicator hm]
  exact setLIntegral_congr (h.superlevel_ae_radius hr.1)

variable {a : ℝ} {k : ℕ}

theorem plateau_le_radius (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (hfa : f a = f 0)
    (hr : r ∈ Ioo (0 : ℝ) 1) : a ≤ radius f r :=
  h.le_radius ha hr.1 (by rw [hfa, hhalf]; linarith [hr.2])

private theorem integrable_excess (ha : 0 ≤ a) (hk : k ≤ 2) :
    IntegrableOn (fun y => f y * (y - a) ^ k) (Ioi a) := by
  by_cases h0 : k = 0
  · simpa [h0] using (h.integrable.integrableOn (s := Ioi a))
  have hi := h.integrable_mul_iff.mpr (h.integrable_absMoment (k := k) (by omega))
  refine Integrable.mono_nonneg hi.integrableOn ?_ ?_ ?_
  · have := h.measurable
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (h.nonneg y) (pow_nonneg (sub_nonneg.mpr (le_of_lt hy)) k)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr (le_of_lt hy))
      ((sub_le_self y ha).trans (le_abs_self y)) k) (h.nonneg y)

omit h in
private theorem lintegral_excess_interval (k : ℕ) {b : ℝ} (hab : a ≤ b) :
    (∫⁻ z in Ioc a b, ENNReal.ofReal (((k : ℝ) + 1) * (z - a) ^ k)) =
      ENNReal.ofReal ((b - a) ^ (k + 1)) := by
  have hi : IntegrableOn (fun z => ((k : ℝ) + 1) * (z - a) ^ k) (Ioc a b) :=
    (show Continuous (fun z => ((k : ℝ) + 1) * (z - a) ^ k) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hn : ∀ᵐ z ∂volume.restrict (Ioc a b), 0 ≤ ((k : ℝ) + 1) * (z - a) ^ k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hz.1.le) k)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_comp_sub_right
      (fun z => z ^ k) a, integral_pow, sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero,
    mul_div_cancel₀ _ (by positivity)]

/-- Integrating the powers above a plateau of half-width `a` gives the
moments of the excess half-length. This includes (19) when `a = 0`. -/
private theorem lintegral_radius_excess (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a)
    (hfa : f a = f 0) (hk : k ≤ 2) :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((radius f r - a) ^ (k + 1))) =
      ENNReal.ofReal (2 * ((k : ℝ) + 1) * tailMoment f k a) := by
  let φ := fun z => ((k : ℝ) + 1) * (z - a) ^ k
  let ψ := (Ioi a).indicator (fun z => ENNReal.ofReal (φ z))
  have hm : Measurable φ := by unfold φ; fun_prop
  have hl := h.lintegral_radius hhalf (ψ := ψ) (hm.ennreal_ofReal.indicator measurableSet_Ioi)
  rw [ENNReal.eq_div_iff (by norm_num) (by simp)] at hl
  have hh : (∫⁻ z, ψ z ∂law f) = ENNReal.ofReal (((k : ℝ) + 1) * tailMoment f k a) := by
    have hi := (h.integrable_excess ha hk).integrable.const_mul ((k : ℝ) + 1)
    have hn : ∀ᵐ z ∂volume.restrict (Ioi a), 0 ≤ ((k : ℝ) + 1) * (f z * (z - a) ^ k) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_nonneg (by positivity)
        (mul_nonneg (h.nonneg z) (pow_nonneg (sub_nonneg.mpr (le_of_lt hz)) k))
    rw [show ψ = _ from rfl, lintegral_indicator measurableSet_Ioi, law,
      setLIntegral_withDensity_eq_setLIntegral_mul _ h.measurable.ennreal_ofReal
        hm.ennreal_ofReal measurableSet_Ioi,
      tailMoment, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hi hn]
    apply lintegral_congr
    intro z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (h.nonneg z), mul_left_comm]
  rw [mul_assoc, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, ← hh]
  refine Eq.trans ?_ hl.symm
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hra := h.plateau_le_radius hhalf ha hfa hr
  have hs : Ioi a ∩ Icc (-radius f r) (radius f r) = Ioc a (radius f r) := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.2⟩,
      fun hz => ⟨hz.1, (neg_nonpos.mpr (ha.trans hra)).trans (ha.trans hz.1.le), hz.2⟩⟩
  dsimp only [ψ]
  rw [setLIntegral_indicator measurableSet_Ioi, hs]
  exact (lintegral_excess_interval k hra).symm

theorem integrable_radius_excess (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a)
    (hfa : f a = f 0) (hk : k ≤ 2) :
    IntegrableOn (fun r => (radius f r - a) ^ (k + 1)) (Ioo 0 1) := by
  have hm := ((h.measurable_radius.sub_const a).pow_const (k + 1))
  have hn : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (radius f r - a) ^ (k + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact pow_nonneg (sub_nonneg.mpr (h.plateau_le_radius hhalf ha hfa hr)) _
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
  rw [h.lintegral_radius_excess hhalf ha hfa hk]
  exact ENNReal.ofReal_ne_top

theorem radius_excess (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (hfa : f a = f 0) (hk : k ≤ 2) :
    (∫ r in Ioo (0 : ℝ) 1, (radius f r - a) ^ (k + 1)) =
      2 * ((k : ℝ) + 1) * tailMoment f k a := by
  have hn : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (radius f r - a) ^ (k + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact pow_nonneg (sub_nonneg.mpr (h.plateau_le_radius hhalf ha hfa hr)) _
  have hi := h.integrable_radius_excess hhalf ha hfa hk
  have hnn := h.tailMoment_nonneg k a
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn) (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  exact h.lintegral_radius_excess hhalf ha hfa hk

theorem integrable_radius_pow (hhalf : f 0 = 1 / 2) (hk : k ≤ 3) :
    IntegrableOn (fun r => radius f r ^ k) (Ioo 0 1) := by
  cases k with
  | zero =>
    simp only [pow_zero]
    exact integrableOn_const (by simp)
  | succ k =>
    simpa only [sub_zero] using
      h.integrable_radius_excess hhalf le_rfl rfl (show k ≤ 2 by omega)

theorem radius_integral (hhalf : f 0 = 1 / 2) :
    (∫ r in Ioo (0 : ℝ) 1, radius f r) = 1 := by
  have he := h.radius_excess hhalf le_rfl rfl (show 0 ≤ 2 by decide)
  norm_num [tailMoment, h.integral_Ioi] at he
  exact he

theorem radius_sq (hhalf : f 0 = 1 / 2) :
    (∫ r in Ioo (0 : ℝ) 1, radius f r ^ 2) = 2 * absMoment f 1 := by
  have he := h.radius_excess hhalf le_rfl rfl (show 1 ≤ 2 by decide)
  simp only [tailMoment, sub_zero, h.absMoment_Ioi] at he
  rw [he]
  push_cast
  ring

theorem radius_cube (hhalf : f 0 = 1 / 2) :
    (∫ r in Ioo (0 : ℝ) 1, radius f r ^ 3) = v ^ 2 := by
  have he := h.radius_excess hhalf le_rfl rfl (show 2 ≤ 2 by decide)
  simp only [tailMoment, sub_zero, h.absMoment_Ioi] at he
  rw [he, absMoment, show (fun z : ℝ => |z| ^ 2) = (fun z => z ^ 2) from funext sq_abs,
    h.secondMoment]
  push_cast
  ring

end IsNoise
end UnifBest
