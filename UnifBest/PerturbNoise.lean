module

public import UnifBest.Examples
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Preserving the noise class under multiplicative perturbations

A convexity bound for the perturbed potential controls the error in
the concavity inequality for the logarithmic factor. Vanishing mass
and second moment of the variation preserve the two affine constraints.
-/

public section

open MeasureTheory Real Set
open scoped Topology

namespace UnifBest.IsNoise

variable {v : ℝ} {f u : ℝ → ℝ}

private theorem log_factor_bound {x y : ℝ} (hx : 0 < 1 + x) (hy : 0 < 1 + y) :
    (1 + y) * (log (1 + x) - log (1 + y)) ≤ x - y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have hm := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hy.ne'] at hm
  linarith only [hm]

variable (h : IsNoise v f)
include h

private theorem perturb_logConcave (hb : ∀ x, 0 < f x → |u x| ≤ 1 / 2)
    (hc : ConvexOn ℝ {x | 0 < f x} (fun x => -log (f x) - 2 * u x)) :
    ConcaveOn ℝ {x | 0 < f x * (1 + u x)} (fun x => log (f x * (1 + u x))) := by
  have hpos (x : ℝ) (hx : 0 < f x) : 0 < 1 + u x := by
    linarith only [(abs_le.mp (hb x hx)).1]
  have he : {x | 0 < f x * (1 + u x)} = {x | 0 < f x} := by
    ext x
    simp only [mem_ofPred_eq]
    refine ⟨fun h₀ => (h.nonneg x).lt_of_ne ?_, fun hx => mul_pos hx (hpos x hx)⟩
    intro hx
    simp [← hx] at h₀
  rw [he]
  refine ⟨h.logConcave.1, ?_⟩
  intro x hx y hy a b ha hb' hab
  have hz := h.logConcave.1 hx hy ha hb' hab
  have hgap := h.logConcave.2 hx hy ha hb' hab
  have hgap' := hc.2 hx hy ha hb' hab
  simp only [mem_ofPred_eq, smul_eq_mul] at hx hy hz hgap hgap' ⊢
  let z := a * x + b * y
  change 0 < f z at hz
  have hz' : 0 ≤ 1 + u z - 1 / 2 := by linarith only [(abs_le.mp (hb z hz)).1]
  have h₁ := mul_le_mul_of_nonneg_left (log_factor_bound (hpos x hx) (hpos z hz)) ha
  have h₂ := mul_le_mul_of_nonneg_left (log_factor_bound (hpos y hy) (hpos z hz)) hb'
  have h₃ := mul_nonneg hz' (sub_nonneg.mpr hgap)
  have h₄ := congrArg (fun r => r * ((1 + u z) * log (1 + u z) - u z)) hab
  rw [log_mul hx.ne' (hpos x hx).ne', log_mul hy.ne' (hpos y hy).ne',
    log_mul hz.ne' (hpos z hz).ne']
  apply le_of_mul_le_mul_left _ (hpos z hz)
  linarith only [h₁, h₂, h₃, h₄, hgap']

/-- A bounded even perturbation satisfying the two moment conditions
and the convexity constraint gives another noise of the same variance. -/
theorem perturb (hu : Continuous u) (hs : ∀ x, u x = u (-x))
    (hb : ∀ x, 0 < f x → |u x| ≤ 1 / 2)
    (hc : ConvexOn ℝ {x | 0 < f x} (fun x => -log (f x) - 2 * u x))
    (hm : (∫ x, f x * u x) = 0) (hp : (∫ x, f x * (u x * x ^ 2)) = 0) :
    IsNoise v (fun x => f x * (1 + u x)) := by
  have := h.probability
  have hbound : ∀ᵐ x ∂law f, ‖u x‖ ≤ 1 / 2 := by
    rw [law, ae_withDensity_iff h.measurable.ennreal_ofReal]
    filter_upwards with x hx
    rw [norm_eq_abs]
    exact hb x (ENNReal.ofReal_ne_zero_iff.mp hx)
  have hm' := h.integrable_mul_iff.mpr
    (Integrable.of_bound hu.aestronglyMeasurable (1 / 2) hbound)
  have hp' := h.integrable_mul_iff.mpr
    (h.finitePower.bdd_mul hu.aestronglyMeasurable hbound)
  have hi := h.integrable_mul_iff.mpr h.finitePower
  let g := fun x => f x * (1 + u x)
  have hg : Measurable g := h.measurable.mul (measurable_const.add hu.measurable)
  have hn (x : ℝ) : 0 ≤ g x := by
    unfold g
    rcases (h.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    exact mul_nonneg hx.le (by linarith only [(abs_le.mp (hb x hx)).1])
  have h₁ : g = fun x => f x + f x * u x := by ext x; unfold g; ring
  have h₂ : (fun x => g x * x ^ 2) = fun x => f x * x ^ 2 + f x * (u x * x ^ 2) := by
    ext x
    unfold g
    ring
  change IsNoise v g
  refine ⟨hg, hn, ?_, ?_, h.perturb_logConcave hb hc, ?_, ?_⟩
  · have hgi : Integrable g := h₁.symm ▸ h.integrable.fun_add hm'
    constructor
    rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hn), h₁,
      integral_add h.integrable hm', h.integral, hm, add_zero, ENNReal.ofReal_one]
  · intro x
    unfold g
    rw [h.symmetric x, hs x]
  · rw [law, integrable_withDensity_iff_integrable_smul' hg.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
    rw [h₂]
    exact hi.fun_add hp'
  · rw [law, integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
    rw [h₂, integral_add hi hp', h.integral_mul (fun x => x ^ 2), h.secondMoment, hp, add_zero]

/-- If the variation is nonzero in the interior, the two perturbed laws
differ on a set of positive Lebesgue measure. -/
theorem perturb_ne (hu : Continuous u) (hex : ∃ x ∈ interior {x | 0 < f x}, u x ≠ 0)
    (hplus : IsNoise v (fun x => f x * (1 + u x)))
    (hminus : IsNoise v (fun x => f x * (1 + -u x))) :
    law (fun x => f x * (1 + u x)) ≠ law (fun x => f x * (1 + -u x)) := by
  intro he
  obtain ⟨x, hx, hu₀⟩ := hex
  have hne : f x * (1 + u x) ≠ f x * (1 + -u x) := by
    intro heq
    have hp : 0 < f x := interior_subset hx
    have hh := mul_left_cancel₀ hp.ne' heq
    exact hu₀ (by linarith only [hh])
  have hc := h.continuousAt hx
  have h₁ := hc.mul (continuousAt_const (y := (1 : ℝ)) |>.add hu.continuousAt)
  have h₂ := hc.mul (continuousAt_const (y := (1 : ℝ)) |>.add hu.continuousAt.neg)
  have hm : {z | f z * (1 + u z) ≠ f z * (1 + -u z)} ∈ 𝓝 x :=
    (h₁.sub h₂).eventually_ne (sub_ne_zero.mpr hne) |>.mono fun _ hz => sub_ne_zero.mp hz
  have hae := hplus.ae_eq_of_law_eq hminus.measurable hminus.nonneg he
  exact (Measure.measure_pos_of_mem_nhds volume hm).ne' (ae_iff.mp hae)

end UnifBest.IsNoise
