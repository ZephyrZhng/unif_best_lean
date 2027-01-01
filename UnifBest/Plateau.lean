module

public import UnifBest.Flow
public import UnifBest.Endpoints
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The constant part of the density

For a density normalized to have peak one half, define the largest radius
at which the peak persists. If the law is nonuniform, the radius is
strictly less than one and has positive tail mass.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped Topology

noncomputable section

namespace UnifBest

/-- Half-width of the interval on which the density equals its peak. -/
def plateauRadius (f : ℝ → ℝ) : ℝ := sSup {b : ℝ | 0 ≤ b ∧ f b = f 0}

namespace IsNoise

variable {v a : ℝ} {f : ℝ → ℝ} (h : IsNoise v f)
include h

theorem eq_peak_between (ha : 0 ≤ a) (hfa : f a = f 0) :
    EqOn f (fun _ => f 0) (Ioo 0 a) := by
  intro x hx
  exact le_antisymm (h.le_zero x) (hfa ▸ h.antitoneOn hx.1.le ha hx.2.le)

private theorem tail_mass_of_eqOn (ha : 0 ≤ a) (hp : EqOn f (fun _ => f 0) (Ioo 0 a)) :
    tail f a = 1 / 2 - a * f 0 := by
  have he := intervalIntegral.integral_Ioi_sub_Ioi h.integrable.integrableOn ha
  rw [h.integral_Ioi, intervalIntegral.integral_congr_Ioo_of_le ha hp,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at he
  unfold tail
  linarith

/-- Under the peak normalization the tail probability of `|Z|` is `1 - a`. -/
theorem plateau_mass (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (hfa : f a = f 0) :
    2 * tail f a = 1 - a := by
  rw [h.tail_mass_of_eqOn ha (h.eq_peak_between ha hfa), hhalf]
  ring

theorem plateau_scale (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (hfa : f a = f 0) :
    tailScale f a = 1 - a := by
  rw [tailScale, hfa, hhalf, ← h.plateau_mass hhalf ha hfa]
  ring

/-- Nonuniformity excludes a jump to zero at the very end of the plateau.
Consequently the density takes its peak value at the maximal radius. -/
theorem plateauRadius_spec (hhalf : f 0 = 1 / 2) (hnu : law f ≠ uniformLaw 1) :
    0 ≤ plateauRadius f ∧ plateauRadius f < 1 ∧
    f (plateauRadius f) = f 0 ∧ 0 < tail f (plateauRadius f) ∧
    ∀ y, plateauRadius f < y → f y < f 0 := by
  let a := plateauRadius f
  let P := {y : ℝ | 0 ≤ y ∧ f y = f 0}
  have hz : 0 ∈ P := ⟨le_rfl, rfl⟩
  have hbd : BddAbove P := by
    refine ⟨1, ?_⟩
    intro y hy
    have ht : 0 ≤ tail f y := setIntegral_nonneg measurableSet_Ioi fun x _ => h.nonneg x
    linarith [h.plateau_mass hhalf hy.1 hy.2]
  have ha : 0 ≤ a := le_csSup hbd hz
  have hp : EqOn f (fun _ => f 0) (Ioo 0 a) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup (s := P) ⟨0, hz⟩ hx.2
    exact h.eq_peak_between hy.1 hy.2 ⟨hx.1, hxy⟩
  have hs : 0 < tail f a := by
    by_contra! hn
    have he : tail f a = 0 :=
      le_antisymm hn (setIntegral_nonneg measurableSet_Ioi fun x _ => h.nonneg x)
    have he' := (integral_eq_zero_iff_of_nonneg h.nonneg h.integrable.integrableOn).mp he
    apply hnu
    rw [show (1 : ℝ) = scale f by rw [h.scale_eq, hhalf]; norm_num]
    apply h.uniform_of_ae_const
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [Measure.ae_ne volume a, (ae_restrict_iff' measurableSet_Ioi).mp he']
      with y hy hy' hy0 hyf
    rcases lt_or_gt_of_ne hy with hya | hay
    · exact hp ⟨hy0, hya⟩
    exact (hyf.ne' (hy' hay)).elim
  have hfa : f a = f 0 := by
    rcases ha.eq_or_lt with h0 | h0
    · exact congrArg f h0.symm
    have hc := h.continuousAt (h.interior_of_tail ha hs)
    apply tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio a)))
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0)] with y hy hy'
    exact (hp ⟨hy', hy⟩).symm
  refine ⟨ha, ?_, hfa, hs, ?_⟩
  · change a < 1
    linarith [h.plateau_mass hhalf ha hfa]
  · intro y hy
    exact (h.le_zero y).lt_of_ne fun he =>
      hy.not_ge (le_csSup hbd ⟨ha.trans hy.le, he⟩)

/-- The entropy decomposition in `eqn:tailentropy`. -/
theorem plateau_entropy (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (hfa : f a = f 0)
    (hs : 0 < tail f a) : entropy f = log 2 + (1 - a) * tailEntropy f a := by
  have hp := h.eq_peak_between ha hfa
  have hc : EqOn (fun y => f y * log (f y)) (fun _ => f 0 * log (f 0)) (Ioo 0 a) := by
    intro y hy
    simp only [show f y = f 0 from hp hy]
  have he := intervalIntegral.integral_Ioi_sub_Ioi h.integrable_entropy.integrableOn ha
  rw [h.entropy_Ioi, intervalIntegral.integral_congr_Ioo_of_le ha hc,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, hhalf, log_div one_ne_zero
      (by norm_num : (2 : ℝ) ≠ 0), log_one] at he
  have ht := h.plateau_mass hhalf ha hfa
  rw [tailEntropy, hfa, hhalf, log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), log_one,
    ← ht, mul_sub, mul_assoc 2 (tail f a) (_ / _), mul_div_cancel₀ _ hs.ne']
  unfold tail at *
  nlinarith [congrArg (fun r => r * log 2) ht]

end IsNoise

/-- The rescaled conditional density on the positive half-line. -/
def excessDensity (f : ℝ → ℝ) (a y : ℝ) : ℝ := 2 * f (a + (1 - a) * y)

/-- Length of the superlevel set of the rescaled conditional density. -/
def excessLength (f : ℝ → ℝ) (a u : ℝ) : ℝ :=
  volume.real {y | 0 < y ∧ u < excessDensity f a y}

theorem integral_rescale_Ioi (g : ℝ → ℝ) {a : ℝ} (ha : a < 1) :
    (∫ y in Ioi (0 : ℝ), g (a + (1 - a) * y)) = (∫ z in Ioi a, g z) / (1 - a) := by
  rw [integral_comp_mul_left_Ioi (fun x => g (a + x)) 0 (sub_pos.mpr ha), mul_zero,
    smul_eq_mul, div_eq_inv_mul, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi, ← integral_add_left_eq_self ((Ioi a).indicator g) a]
  simp [indicator]

namespace IsNoise

variable {v a : ℝ} {f : ℝ → ℝ} (h : IsNoise v f)
include h

theorem plateau_probability (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (hfa : f a = f 0) :
    (law f).real {z | a < |z|} = 1 - a := by
  let g := (Ioi a).indicator (fun _ : ℝ => (1 : ℝ))
  have he := integral_comp_abs (f := fun z => f z * g z)
  simp only [h.abs_eq] at he
  rw [h.integral_mul (fun z => g |z|)] at he
  have hg : (fun z => g |z|) = {z | a < |z|}.indicator (fun _ => (1 : ℝ)) := by
    ext z
    simp [g, indicator]
  rw [hg, integral_indicator_const _ (measurableSet_lt measurable_const (by fun_prop)),
    smul_eq_mul, mul_one] at he
  have hg' : (fun z => f z * g z) = (Ioi a).indicator f := by
    ext z
    simp [g, indicator, mul_ite]
  rw [hg', setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right
    (Ioi_subset_Ioi ha)] at he
  exact he.trans (h.plateau_mass hhalf ha hfa)

/-- Integration against the conditional density, with arbitrary test function. -/
theorem excessDensity_test (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1) (hfa : f a = f 0)
    (ψ : ℝ → ℝ) :
    (∫ y in Ioi (0 : ℝ), excessDensity f a y * ψ y) =
      (∫ z in Ioi a, f z * ψ ((z - a) / (1 - a))) / tail f a := by
  have ht := sub_pos.mpr ha'
  have hs : 0 < tail f a := by linarith [h.plateau_mass hhalf ha hfa]
  have he := integral_rescale_Ioi (fun z => f z * ψ ((z - a) / (1 - a))) ha'
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ ht.ne'] at he
  simp only [excessDensity, mul_assoc]
  rw [integral_const_mul, he, ← h.plateau_mass hhalf ha hfa]
  field_simp

theorem excessDensity_mass (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1)
    (hfa : f a = f 0) : (∫ y in Ioi (0 : ℝ), excessDensity f a y) = 1 := by
  have hs : 0 < tail f a := by linarith [h.plateau_mass hhalf ha hfa]
  unfold tail at hs
  simpa only [mul_one, tail, div_self hs.ne'] using
    h.excessDensity_test hhalf ha ha' hfa (fun _ => 1)

theorem integrable_excessDensity (ha' : a < 1) : Integrable (excessDensity f a) :=
  ((h.integrable.comp_add_left a).comp_mul_left' (sub_pos.mpr ha').ne').const_mul 2

theorem integrable_excessDensity_entropy (ha' : a < 1) :
    Integrable (fun y => excessDensity f a y * log (excessDensity f a y)) := by
  have hi := ((h.integrable.mul_const (log 2)).fun_add h.integrable_entropy).const_mul 2
  apply ((hi.comp_add_left a).comp_mul_left' (sub_pos.mpr ha').ne').congr
  filter_upwards with y
  unfold excessDensity
  by_cases hy : f (a + (1 - a) * y) = 0
  · simp [hy]
  rw [log_mul two_ne_zero hy]
  ring

/-- The entropy of the rescaled conditional density is the tail entropy `r`. -/
theorem excessDensity_entropy (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1)
    (hfa : f a = f 0) :
    -(∫ y in Ioi (0 : ℝ), excessDensity f a y * log (excessDensity f a y)) = tailEntropy f a := by
  have ht := sub_pos.mpr ha'
  have hs : 0 < tail f a := by linarith [h.plateau_mass hhalf ha hfa]
  rw [h.excessDensity_test hhalf ha ha' hfa (fun y => log (excessDensity f a y))]
  have he (z : ℝ) : f z * log (excessDensity f a ((z - a) / (1 - a))) =
      f z * log 2 + f z * log (f z) := by
    rw [excessDensity, mul_div_cancel₀ _ ht.ne', add_sub_cancel]
    by_cases hz : f z = 0
    · simp [hz]
    rw [log_mul two_ne_zero hz, mul_add]
  simp only [he]
  rw [integral_add (h.integrable.mul_const _).integrableOn h.integrable_entropy.integrableOn,
    integral_mul_const, tailEntropy, hfa, hhalf, log_div one_ne_zero two_ne_zero, log_one]
  unfold tail at *
  field_simp
  ring

end IsNoise

end UnifBest
