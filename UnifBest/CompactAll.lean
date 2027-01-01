module

public import UnifBest.CompactClass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compactness at fixed variance and attainment on bounded supports

A second moment bound forces a positive peak. Monotonicity of the
density on the positive axis then gives a uniform drop by distance
`6 * v`, which log-concavity propagates to an exponential tail bound.
This supplies a common integrable envelope even for unbounded supports.
-/

public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace UnifBest

variable {v D : ℝ} {f : ℝ → ℝ}

namespace IsNoise

variable (h : IsNoise v f)
include h

/-- At least two thirds of the mass is in `[-v,v]`, so the peak cannot
be smaller than one third of the reciprocal of the scale. -/
theorem density_peak_lower (hv : 0 < v) : 1 / 3 ≤ v * f 0 := by
  let s := Icc (-v) v
  have hi : IntegrableOn (fun _ : ℝ => f 0) s :=
    continuous_const.integrableOn_Icc
  have hi₂ := (h.integrable_mul_iff.mpr h.finitePower).div_const (v ^ 2)
  have hh : (∫ x, f x) ≤
      ∫ x, s.indicator (fun _ => f 0) x + f x * x ^ 2 / v ^ 2 := by
    refine integral_mono h.integrable
      ((hi.integrable_indicator measurableSet_Icc).fun_add hi₂) ?_
    intro x
    dsimp only
    by_cases hx : |x| ≤ v
    · rw [indicator_of_mem (show x ∈ s from abs_le.mp hx)]
      exact (h.le_zero x).trans (le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (h.nonneg x) (sq_nonneg x)) (sq_nonneg v)))
    · rw [indicator_of_notMem (show x ∉ s from mt abs_le.mpr hx), zero_add,
        le_div_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (h.nonneg x)
      simpa using pow_le_pow_left₀ hv.le (le_of_not_ge hx) 2
  rw [h.integral, integral_add (hi.integrable_indicator measurableSet_Icc) hi₂,
    integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, integral_div,
    h.integral_mul (fun x => x ^ 2), h.secondMoment] at hh
  rw [volume_real_Icc, max_eq_left (by linarith : 0 ≤ v - -v),
    show v ^ 2 / 3 / v ^ 2 = 1 / 3 by field_simp] at hh
  linarith only [hh]

private theorem density_drop (hv : 0 < v) : f (6 * v) * exp 1 ≤ f 0 := by
  have hh : (∫ _ in Icc (-(6 * v)) (6 * v), f (6 * v)) ≤ ∫ x, f x := by
    refine le_trans (setIntegral_mono_on continuous_const.integrableOn_Icc h.integrable.integrableOn
      measurableSet_Icc ?_) (setIntegral_le_integral h.integrable (ae_of_all _ h.nonneg))
    intro x hx
    rw [← h.abs_eq x]
    exact h.antitoneOn (abs_nonneg _) (show 0 ≤ 6 * v by positivity) (abs_le.mpr hx)
  rw [setIntegral_const, volume_real_Icc, max_eq_left (by linarith : 0 ≤ 6 * v - -(6 * v)),
    smul_eq_mul, h.integral] at hh
  apply le_trans (mul_le_mul_of_nonneg_left exp_one_lt_three.le (h.nonneg _))
  apply le_of_mul_le_mul_left _ hv
  linarith only [hh, h.density_peak_lower hv]

private theorem density_tail (hv : 0 < v) {x : ℝ} (hx : 6 * v ≤ x) :
    f x ≤ f 0 * exp (-x / (6 * v)) := by
  have ha : 0 < 6 * v := by positivity
  have hx' := ha.trans_le hx
  rcases (h.nonneg x).eq_or_lt with he | he
  · rw [← he]
    exact mul_nonneg h.pos_zero.le (exp_pos _).le
  have hfa := he.trans_le (h.antitoneOn ha.le hx'.le hx)
  have hdrop := log_le_log (mul_pos hfa (exp_pos _)) (h.density_drop hv)
  rw [log_mul hfa.ne' (exp_pos _).ne', log_exp] at hdrop
  have hm := h.logConcave.2 he h.pos_zero (div_pos ha hx').le
    (sub_nonneg.mpr ((div_le_one hx').mpr hx)) (by ring)
  simp only [smul_eq_mul, div_mul_cancel₀ _ hx'.ne', mul_zero, add_zero] at hm
  have hl : 6 * v / x * (log (f x) - log (f 0)) ≤ -1 := by linarith only [hm, hdrop]
  rw [← log_le_log_iff he (mul_pos h.pos_zero (exp_pos _)),
    log_mul h.pos_zero.ne' (exp_pos _).ne', log_exp]
  field_simp at hl ⊢
  linarith only [hl]

/-- A single multiple of a Laplace density dominates the full noise
class for a given positive variance. -/
theorem density_laplace_bound (hv : 0 < v) (x : ℝ) :
    f x ≤ 6 * √6 * exp 1 * laplaceDensity (6 * v) x := by
  have hb : f x ≤ f 0 * exp (1 + -|x| / (6 * v)) := by
    rcases le_total (6 * v) |x| with hx | hx
    · rw [← h.abs_eq x]
      exact (h.density_tail hv hx).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) h.pos_zero.le)
    · have h1 : 1 ≤ exp (1 + -|x| / (6 * v)) := by
        apply one_le_exp_iff.mpr
        field_simp
        linarith
      exact (h.le_zero x).trans (le_mul_of_one_le_right h.pos_zero.le h1)
  apply hb.trans
  apply (mul_le_mul_of_nonneg_right (h.density_bound hv 0) (exp_pos _).le).trans_eq
  rw [laplaceDensity, exp_add]
  field_simp

end IsNoise

/-- Sequential compactness at a fixed variance, with arbitrary support. -/
theorem compact_noise_all (hv : 0 < v) {F : ℕ → ℝ → ℝ} (hF : ∀ n, IsNoise v (F n)) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono φ ∧ IsNoise v f ∧
      (∀ x, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => ∫ x, |F (φ n) x - f x|) atTop (𝓝 0) := by
  have hL := laplaceDensity_isNoise_scale (show 0 < 6 * v by positivity)
  let C := 6 * √6 * exp 1
  refine compact_noise_pointwise hv hF (hL.integrable.const_mul C) ?_
    (fun n x => (hF n).density_laplace_bound hv x)
  simp_rw [mul_assoc]
  exact (hL.integrable_mul_iff.mpr hL.finitePower).const_mul C

/-- Attainment for a functional continuous in the integral of the absolute
difference. The image of the bounded-support class is compact in the reals. -/
theorem bounded_noise_max (hv : 0 < v) (hD : v ≤ D) (J : (ℝ → ℝ) → ℝ)
    (hJ : ∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), (∀ n, IsNoise v (F n)) → IsNoise v f →
      Tendsto (fun n => ∫ x, |F n x - f x|) atTop (𝓝 0) →
      Tendsto (fun n => J (F n)) atTop (𝓝 (J f))) :
    ∃ f, IsNoise v f ∧ (∀ x, D < |x| → f x = 0) ∧
      ∀ g, IsNoise v g → (∀ x, D < |x| → g x = 0) → J g ≤ J f := by
  let S := {y | ∃ f, IsNoise v f ∧ (∀ x, D < |x| → f x = 0) ∧ J f = y}
  have hs : S.Nonempty := by
    refine ⟨_, uniformDensity v, uniformDensity_isNoise hv, ?_, rfl⟩
    intro x hx
    exact ite_eq_right (hD.trans_lt hx).not_ge
  have hc : IsCompact S := by
    apply isCompact_iff_isSeqCompact.mpr
    intro y hy
    choose F hF hB he using hy
    obtain ⟨φ, f, hφ, hf, hb, hi⟩ := compact_bounded_noise hv hD hF hB
    refine ⟨J f, ⟨f, hf, hb, rfl⟩, φ, hφ, ?_⟩
    exact (hJ (F ∘ φ) f (fun n => hF (φ n)) hf hi).congr'
      (Eventually.of_forall fun n => he (φ n))
  obtain ⟨a, ⟨f, hf, hb, rfl⟩, hmax⟩ := hc.exists_isGreatest hs
  exact ⟨f, hf, hb, fun g hg hgb => hmax ⟨g, hg, hgb, rfl⟩⟩

end UnifBest
