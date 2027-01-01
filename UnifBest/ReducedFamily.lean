module

public import UnifBest.StraightComparison
public import UnifBest.Counterexample
import UnifBest.CompactNoise

/-!
# Realizing all parameters of the reduced family

The converse in (31) is independent of the localization argument.
For each pair of probabilities we construct the normalized density.
The closed endpoint convention in `ExponentialTail` fixes its point
values, so uniqueness here is even pointwise.
-/

public section
open MeasureTheory Real Set

namespace UnifBest
namespace Straight

variable {a c γ : ℝ}

private theorem capped_prob (ha : 0 ≤ a) (hac : a < c) (hγ : 0 < γ)
    (hm : γ * (1 - a) = 1 - exp (-(γ * (c - a)))) :
    IsProbabilityMeasure (law (capped a c γ)) := by
  let w (z : ℝ) := exp (-γ * max (z - a) 0) / 2
  have hw : Continuous w := by unfold w; fun_prop
  have hmeas : Measurable (capped a c γ) := by
    unfold capped
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const
  have hnn (z : ℝ) : 0 ≤ capped a c γ z := by unfold capped; split <;> positivity
  have he : (∫ z, (1 : ℝ) ∂law (capped a c γ)) =
      2 * ∫ z in Ioc 0 c, w z := by
    rw [law, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hnn _), smul_eq_mul, mul_one]
    change (∫ z, (Iic c).indicator w |z|) = _
    rw [integral_comp_abs, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  have h₀ : (∫ z in Ioc 0 a, w z) = a / 2 := by
    rw [setIntegral_congr_fun (g := fun _ => (1:ℝ)/2) measurableSet_Ioc
      (fun z hz => by simp [w, max_eq_right (sub_nonpos.mpr hz.2)]),
      setIntegral_const, Real.volume_real_Ioc_of_le ha, smul_eq_mul]
    ring
  have h₁ : (∫ z in Ioc a c, w z) = (1 - a) / 2 := by
    rw [setIntegral_congr_fun (g := fun z => exp (-γ * (z - a)) / 2) measurableSet_Ioc
      (fun z hz => by simp [w, max_eq_left (sub_nonneg.mpr hz.1.le)]),
      integral_div, exp_interval hγ hac.le, neg_mul, ← hm, mul_div_cancel_left₀ _ hγ.ne']
  apply isProbabilityMeasure_iff_real.mpr
  simp only [integral_const, smul_eq_mul, mul_one] at he
  rw [he, ← intervalIntegral.integral_of_le (ha.trans hac.le),
    ← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable 0 a)
      (hw.intervalIntegrable a c), intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_of_le hac.le, h₀, h₁]
  ring


private theorem capped_exists (ha : 0 ≤ a) (ha' : a < 1) (hac : a < c) (hγ : 0 < γ)
    (hm : γ * (1 - a) = 1 - exp (-(γ * (c - a)))) :
    ∃ v : ℝ, 0 < v ∧ IsNoise v (capped a c γ) ∧ capped a c γ 0 = 1/2 ∧
      ExponentialTail (capped a c γ) (1 - a) (γ * (1 - a)) := by
  let w (z : ℝ) := exp (-γ * max (z - a) 0) / 2
  have hw : Continuous w := by unfold w; fun_prop
  have hw' : AntitoneOn w (Icc 0 c) := by
    intro x _ y _ hxy
    unfold w
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (max_le_max (sub_le_sub_right hxy a) le_rfl)
        (neg_nonpos.mpr hγ.le))) two_pos.le
  have h := compact_noise (f := capped a c γ) (ha.trans_lt hac) hw.continuousOn hw'
    (fun _ _ => div_pos (exp_pos _) two_pos) (fun _ => rfl) (capped_prob ha hac hγ hm)
  let := h.probability
  have hpos : 0 < ∫ z : ℝ, z ^ 2 ∂law (capped a c γ) := by
    refine (integral_nonneg (fun z => sq_nonneg z)).lt_of_ne fun he => ?_
    have hz := (integral_eq_zero_iff_of_nonneg (fun z : ℝ => sq_nonneg z)
      h.finitePower).mp he.symm
    have hn : ∀ᵐ z ∂law (capped a c γ), z ≠ 0 :=
      (withDensity_absolutelyContinuous volume (fun z => ENNReal.ofReal (capped a c γ z))).ae_le
        (Measure.ae_ne volume 0)
    obtain ⟨z, hz, hn⟩ := (hz.and hn).exists
    exact hn (sq_eq_zero_iff.mp hz)
  refine ⟨√(3 * ∫ z : ℝ, z ^ 2 ∂law (capped a c γ)), by positivity,
    ⟨h.measurable,h.nonneg,h.probability,h.symmetric,capped_concave a c hγ,h.finitePower,?_⟩,
    ?_, capped_form ha ha' hac hγ hm⟩
  · rw [sq_sqrt (by positivity)]
    ring
  · simp [capped, (ha.trans hac.le), ha]

end Straight


variable {t p : ℝ} {f g : ℝ → ℝ}

private theorem family_exists (ht : 0 < t) (ht' : t ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ (f : ℝ → ℝ) (v : ℝ), 0 < v ∧ IsNoise v f ∧ f 0 = 1/2 ∧ ExponentialTail f t p := by
  have ha := sub_nonneg.mpr ht'
  rcases hp'.eq_or_lt with rfl|hlt
  · obtain ⟨v, hv, hf⟩ := Plateau.isNoise ht ht'
    refine ⟨_, v, hv, hf, ?_, Or.inr ⟨rfl, fun z hz => ?_⟩⟩
    · simp [plateauDensity, max_eq_right (sub_nonpos.mpr ht')]
    · rw [plateauDensity, abs_of_nonneg (ha.trans hz), max_eq_left (sub_nonneg.mpr hz),
        show -(z - (1 - t)) / t = -(1 / t) * (z - (1 - t)) by ring]
      ring
  let b := -log (1 - p)
  have hb : 0 < b := neg_pos.mpr (log_neg (by linarith) (by linarith))
  have hγ : 0 < p / t := by positivity
  have hac : 1 - t < 1 - t + t * b / p := lt_add_of_pos_right _ (by positivity)
  have hm : p / t * (1 - (1 - t)) =
      1 - exp (-(p / t * (1 - t + t * b / p - (1 - t)))) := by
    rw [sub_sub_cancel, div_mul_cancel₀ _ ht.ne', add_sub_cancel_left,
      show p / t * (t * b / p) = b by field_simp]
    simp [b, exp_log (sub_pos.mpr hlt)]
  obtain ⟨v, hv, hf, h₀, he⟩ := Straight.capped_exists ha (sub_lt_self 1 ht) hac hγ hm
  rw [sub_sub_cancel, div_mul_cancel₀ _ ht.ne'] at he
  exact ⟨_, v, hv, hf, h₀, he⟩


private theorem tail_unique (hf : ExponentialTail f t p) (hg : ExponentialTail g t p)
    {z : ℝ} (hz : 1 - t ≤ z) : f z = g z := by
  rcases hf with ⟨b, _, hb, he⟩ | ⟨hp, he⟩ <;>
    rcases hg with ⟨c, _, hc, he'⟩ | ⟨hp', he'⟩
  · have hbc := neg_injective (exp_injective (sub_right_injective (hb.symm.trans hc)))
    subst c
    exact mul_left_cancel₀ two_ne_zero ((he z hz).trans (he' z hz).symm)
  · linarith [exp_pos (-b)]
  · linarith [exp_pos (-c)]
  · exact mul_left_cancel₀ two_ne_zero ((he z hz).trans (he' z hz).symm)

/-- The converse in (31), including the unbounded tail at `p = 1`.
The variance parameter is determined by the density. -/
theorem reduced_family (ht : 0 < t) (ht' : t ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃! f : ℝ → ℝ, ∃ v : ℝ, 0 < v ∧ IsNoise v f ∧ f 0 = 1/2 ∧ ExponentialTail f t p := by
  obtain ⟨f, v, hv, hf, hf₀, hft⟩ := family_exists ht ht' hp hp'
  refine ⟨f, ⟨v, hv, hf, hf₀, hft⟩, ?_⟩
  rintro g ⟨u, _, hg, hg₀, hgt⟩
  funext x
  rw [← hf.abs_eq x, ← hg.abs_eq x]
  rcases le_total (1 - t) |x| with hx|hx
  · exact tail_unique hgt hft hx
  · have h₁ := hf.antitoneOn (abs_nonneg x) (sub_nonneg.mpr ht') hx
    have h₂ := hg.antitoneOn (abs_nonneg x) (sub_nonneg.mpr ht') hx
    linarith only [h₁, h₂, hf₀, hg₀, hf.le_zero |x|, hg.le_zero |x|,
      hft.plateau ht hf₀, hgt.plateau ht hg₀]

end UnifBest
