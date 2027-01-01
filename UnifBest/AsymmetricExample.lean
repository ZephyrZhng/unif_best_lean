module

public import UnifBest.Examples
public import UnifBest.GeneralHighSNR
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A log-concave competitor without symmetry

Centering an exponential random variable of scale `σ` gives mean zero and
variance `σ²`. Its entropy falls strictly below that of the uniform law of
equal variance. The high-power comparison thus reverses the conclusion of
Theorem 1 when symmetry is dropped.
-/

public section

open Real MeasureTheory Set Filter

namespace UnifBest

/-- Density of an exponential of scale `σ` translated to mean zero. -/
@[expose] noncomputable def centeredExponential (σ z : ℝ) : ℝ :=
  if -σ ≤ z then exp (-(z / σ + 1)) / σ else 0

namespace centeredExponential

variable {σ : ℝ}

theorem measurable (σ : ℝ) : Measurable (centeredExponential σ) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) measurable_const

theorem nonneg (hσ : 0 < σ) (z : ℝ) : 0 ≤ centeredExponential σ z := by
  unfold centeredExponential
  split <;> positivity

theorem not_symmetric (hσ : 0 < σ) :
    ¬ ∀ z, centeredExponential σ z = centeredExponential σ (-z) := by
  intro h
  have he := h (2 * σ)
  rw [centeredExponential, centeredExponential, ite_eq_left (by linarith), ite_eq_right (by linarith)] at he
  exact (div_pos (exp_pos _) hσ).ne' he

theorem logConcave (hσ : 0 < σ) :
    ConcaveOn ℝ {z | 0 < centeredExponential σ z} (fun z => log (centeredExponential σ z)) := by
  have hs : {z | 0 < centeredExponential σ z} = Ici (-σ) := by
    ext z
    by_cases hz : -σ ≤ z
    · simp [centeredExponential, hz, hσ, exp_pos]
    · simp [centeredExponential, hz]
  rw [hs]
  have hc := (convexOn_id (convex_Ici (𝕜 := ℝ) (-σ))).neg.smul (inv_pos.mpr hσ).le
  refine (hc.sub (convexOn_const (1 + log σ) (convex_Ici _))).congr ?_
  intro z hz
  simp only [centeredExponential, ite_eq_left (mem_Ici.mp hz), log_div (exp_pos _).ne' hσ.ne',
    log_exp, Pi.sub_apply, Pi.neg_apply, id_eq, smul_eq_mul]
  ring

private theorem integral_mul (hσ : 0 < σ) (g : ℝ → ℝ) :
    (∫ z, centeredExponential σ z * g z) = ∫ z, g z ∂law (centeredExponential σ) := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (measurable σ).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nonneg hσ _), smul_eq_mul]

/-- Moments about the left endpoint follow from the gamma integral. -/
theorem integral_shift_pow (hσ : 0 < σ) (k : ℕ) :
    (∫ z, (z + σ) ^ k ∂law (centeredExponential σ)) = (k.factorial : ℝ) * σ ^ k := by
  rw [← integral_mul hσ, ← integral_sub_right_eq_self _ σ]
  have hfun : (fun z => centeredExponential σ (z - σ) * (z - σ + σ) ^ k) =
      (Ici (0 : ℝ)).indicator (fun z => z ^ k * exp (-(σ⁻¹ * z)) / σ) := by
    funext z
    simp only [centeredExponential, sub_add_cancel, indicator, mem_Ici]
    have he : (z - σ) / σ + 1 = σ⁻¹ * z := by field_simp; ring
    simp only [he, show -σ ≤ z - σ ↔ 0 ≤ z by constructor <;> intro <;> linarith]
    split <;> ring
  have hint := integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (k : ℝ) + 1 by positivity) (inv_pos.mpr hσ)
  rw [one_div, inv_inv, Gamma_nat_eq_factorial, ← Nat.cast_succ, rpow_natCast] at hint
  simp only [Nat.cast_succ, add_sub_cancel_right, rpow_natCast] at hint
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_div, hint, pow_succ]
  field_simp

theorem probability (hσ : 0 < σ) : IsProbabilityMeasure (law (centeredExponential σ)) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa [integral_const] using integral_shift_pow hσ 0

private theorem integrable_shift_pow (hσ : 0 < σ) (k : ℕ) :
    Integrable (fun z => (z + σ) ^ k) (law (centeredExponential σ)) := by
  by_contra hi
  have h := integral_shift_pow hσ k
  rw [integral_undef hi] at h
  have hn := Nat.factorial_pos k
  exact (show 0 < (k.factorial : ℝ) * σ ^ k by positivity).ne h

private theorem integrable_shift (hσ : 0 < σ) :
    Integrable (fun z => z + σ) (law (centeredExponential σ)) := by
  simpa only [pow_one] using integrable_shift_pow hσ 1

private theorem integral_shift (hσ : 0 < σ) :
    (∫ z, z + σ ∂law (centeredExponential σ)) = σ := by
  simpa using integral_shift_pow hσ 1

theorem mean_zero (hσ : 0 < σ) : (∫ z, z ∂law (centeredExponential σ)) = 0 := by
  have := probability hσ
  have h := integral_sub (integrable_shift hσ) (integrable_const σ)
  simpa only [add_sub_cancel_right, integral_shift hσ, integral_const, probReal_univ,
    one_smul, sub_self] using h

theorem secondMoment (hσ : 0 < σ) :
    (∫ z, z ^ 2 ∂law (centeredExponential σ)) = σ ^ 2 := by
  have := probability hσ
  have he : (fun z : ℝ => z ^ 2) =
      fun z => (z + σ) ^ 2 - (2 * σ) * (z + σ) + σ ^ 2 := by funext z; ring
  have hi := integrable_shift_pow hσ 2
  have hj := (integrable_shift hσ).const_mul (2 * σ)
  have hk : Integrable (fun z => (z + σ) ^ 2 - 2 * σ * (z + σ))
      (law (centeredExponential σ)) := hi.sub hj
  rw [he, integral_add hk (integrable_const _), integral_sub hi hj,
    integral_const_mul, integral_shift hσ, integral_shift_pow hσ,
    integral_const, probReal_univ, one_smul]
  norm_num [Nat.factorial]
  ring

theorem finitePower (hσ : 0 < σ) :
    Integrable (fun z => z ^ 2) (law (centeredExponential σ)) := by
  by_contra hi
  have h := secondMoment hσ
  rw [integral_undef hi] at h
  exact (pow_pos hσ 2).ne h

private theorem entropy_integrand (hσ : 0 < σ) :
    (fun z => centeredExponential σ z * log (centeredExponential σ z)) =
    fun z => centeredExponential σ z * (-(z + σ) / σ - log σ) := by
  funext z
  unfold centeredExponential
  split
  · rw [log_div (exp_pos _).ne' hσ.ne', log_exp, neg_div, add_div, div_self hσ.ne']
  · simp

theorem integrable_entropy (hσ : 0 < σ) :
    Integrable (fun z => centeredExponential σ z * log (centeredExponential σ z)) := by
  have := probability hσ
  have hi : Integrable (fun z => -(z + σ) / σ - log σ) (law (centeredExponential σ)) :=
    ((integrable_shift hσ).neg.div_const σ).sub (integrable_const _)
  rw [law, integrable_withDensity_iff_integrable_smul' (measurable σ).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  rw [entropy_integrand hσ]
  simpa only [ENNReal.toReal_ofReal (nonneg hσ _), smul_eq_mul] using hi

theorem entropy_eq (hσ : 0 < σ) : entropy (centeredExponential σ) = 1 + log σ := by
  have := probability hσ
  have hi : Integrable (fun z => -(z + σ) / σ) (law (centeredExponential σ)) :=
    (integrable_shift hσ).neg.div_const σ
  rw [entropy, entropy_integrand hσ, integral_mul hσ, integral_sub hi (integrable_const _),
    integral_div, integral_neg, integral_shift hσ, integral_const, probReal_univ, one_smul,
    neg_div, div_self hσ.ne']
  ring

theorem entropy_lt_uniform (hσ : 0 < σ) :
    entropy (centeredExponential σ) < log (2 * (√3 * σ)) := by
  rw [entropy_eq hσ, ← mul_assoc, log_mul (by positivity) hσ.ne']
  apply add_lt_add_left
  apply (lt_log_iff_exp_lt (by positivity)).mpr
  apply exp_one_lt_three.trans
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg (3 : ℝ)]

/-- No choice of center makes the law symmetric, even after changes of the
density on sets of measure zero. Reflection creates an upper bound on the
support, while the original law gives positive mass to every right tail. -/
theorem law_not_symmetric (hσ : 0 < σ) (a : ℝ) :
    (law (centeredExponential σ)).map (fun z => 2 * a - z) ≠ law (centeredExponential σ) := by
  let b := max (-σ) (2 * a + σ)
  have hpos : 0 < law (centeredExponential σ) (Ioi b) := by
    rw [law, withDensity_apply _ measurableSet_Ioi,
      lintegral_pos_iff_support (measurable σ).ennreal_ofReal]
    refine lt_of_lt_of_le (b := volume.restrict (Ioi b) (Ioi b)) ?_ (measure_mono ?_)
    · simp
    · intro z hz
      have h : -σ ≤ z := (le_max_left _ _).trans (mem_Ioi.mp hz).le
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      rw [centeredExponential, ite_eq_left h]
      exact div_pos (exp_pos _) hσ
  have hzero : (law (centeredExponential σ)).map (fun z => 2 * a - z) (Ioi b) = 0 := by
    have hm : Measurable (fun z : ℝ => 2 * a - z) := by fun_prop
    rw [Measure.map_apply hm measurableSet_Ioi, law, withDensity_apply _ (hm measurableSet_Ioi),
      lintegral_eq_zero_iff (measurable σ).ennreal_ofReal]
    filter_upwards [ae_restrict_mem (hm measurableSet_Ioi)] with z hz
    have hz' : 2 * a + σ < 2 * a - z := (le_max_right _ _).trans_lt (mem_Ioi.mp hz)
    simp [centeredExponential, show ¬-σ ≤ z by linarith]
  exact fun he => hpos.ne' (he ▸ hzero)

theorem centeredDensity (hσ : 0 < σ) :
    CenteredDensity (√3 * σ) (centeredExponential σ) := by
  refine ⟨measurable σ, nonneg hσ, probability hσ, finitePower hσ, ?_, mean_zero hσ,
    integrable_entropy hσ⟩
  rw [secondMoment hσ, mul_pow, sq_sqrt (by norm_num)]
  ring

/-- The centered exponential eventually gives strictly larger capacity than
the uniform noise of the same variance. -/
theorem eventually_uniform_lt (hσ : 0 < σ) :
    ∀ᶠ u in atTop, capacity u (uniformLaw (√3 * σ)) < capacity u (law (centeredExponential σ)) :=
  (centeredDensity hσ).eventually_uniform_lt (by positivity) (entropy_lt_uniform hσ)

/-- A concrete sufficient power threshold. With input power at least twice
the noise variance, the upper estimate for the capacity gap in (5) is
already strictly negative. -/
theorem uniform_lt_of_two_mul_sq_le (hσ : 0 < σ) {u : ℝ} (hu : 2 * σ ^ 2 ≤ u) :
    capacity u (uniformLaw (√3 * σ)) < capacity u (law (centeredExponential σ)) := by
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hv : 0 < √3 * σ := by positivity
  have hσu : 1 + σ ^ 2 / u ≤ 3 / 2 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hu']
    linarith
  have hexp : exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have hh : 2 + log (1 + σ ^ 2 / u) < log ((2 * √3) ^ 2) := by
    apply (lt_log_iff_exp_lt (by positivity)).mpr
    rw [exp_add, exp_log (by positivity), mul_pow, sq_sqrt (by norm_num)]
    exact lt_of_lt_of_eq (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hexp hσu
      (by positivity) (by positivity)) (by norm_num)
  rw [log_pow, Nat.cast_ofNat] at hh
  have h := centeredDensity hσ
  have hgap := (h.high_snr hu' hv).2
  rw [entropy_eq hσ, ← mul_assoc, log_mul (by positivity) hσ.ne',
    mul_pow, sq_sqrt (by norm_num), mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)] at hgap
  apply (ENNReal.toReal_lt_toReal (uniform_capacity_lt_top hu' hv).ne
    (h.capacity_lt_top hu').ne).mp
  linarith only [hgap, hh]

end centeredExponential

/-- At each prescribed variance `v² / 3`, one fixed log-concave density
violates the symmetry-free version of Theorem 1 for all sufficiently large
input powers. -/
theorem asymmetric_counterexample {v : ℝ} (hv : 0 < v) :
    ∃ f : ℝ → ℝ, CenteredDensity v f ∧
      ConcaveOn ℝ {z | 0 < f z} (fun z => log (f z)) ∧
      (∀ a : ℝ, (law f).map (fun z => 2 * a - z) ≠ law f) ∧
      entropy f < log (2 * v) ∧
      ∀ᶠ u in atTop, capacity u (uniformLaw v) < capacity u (law f) := by
  let σ := v / √3
  have hσ : 0 < σ := by unfold σ; positivity
  have hvσ : √3 * σ = v := by unfold σ; field_simp
  refine ⟨centeredExponential σ, ?_, centeredExponential.logConcave hσ,
    centeredExponential.law_not_symmetric hσ, ?_, ?_⟩
  · exact hvσ ▸ centeredExponential.centeredDensity hσ
  · exact hvσ ▸ centeredExponential.entropy_lt_uniform hσ
  · exact hvσ ▸ centeredExponential.eventually_uniform_lt hσ

end UnifBest
