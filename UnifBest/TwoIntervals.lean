module

public import UnifBest.GeneralHighSNR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing log-concavity

The uniform distribution on two disjoint intervals centered at ±c with
half-width δ has entropy log(4δ). Choosing c to keep the variance fixed
and taking δ small gives arbitrarily large capacity at any positive power.
-/

public section

open MeasureTheory Real Set

namespace UnifBest

/-- The two endpoints at distance `c - δ` are omitted. -/
@[expose] noncomputable def twoIntervals (c δ x : ℝ) : ℝ :=
  (Ioc (c - δ) (c + δ)).indicator (fun _ => 1 / (4 * δ)) |x|

namespace twoIntervals

variable {c δ u v : ℝ}

theorem measurable (c δ : ℝ) : Measurable (twoIntervals c δ) :=
  (measurable_const.indicator measurableSet_Ioc).comp continuous_abs.measurable

theorem nonneg (c : ℝ) (hδ : 0 < δ) (x : ℝ) : 0 ≤ twoIntervals c δ x :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem symmetric (c δ x : ℝ) : twoIntervals c δ x = twoIntervals c δ (-x) := by
  rw [twoIntervals, twoIntervals, abs_neg]

private theorem integral_law (c : ℝ) (hδ : 0 < δ) (g : ℝ → ℝ) :
    (∫ z, g z ∂law (twoIntervals c δ)) = ∫ z, twoIntervals c δ z * g z := by
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (measurable c δ).ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nonneg c hδ _), smul_eq_mul]

private theorem moment (hδ : 0 < δ) (hc : δ < c) (k : ℕ) :
    (∫ z : ℝ, |z| ^ k ∂law (twoIntervals c δ)) =
      2 * (1 / (4 * δ) * (((c + δ) ^ (k+1) - (c - δ) ^ (k+1)) / ((k : ℝ) + 1))) := by
  let g := (Ioc (c - δ) (c + δ)).indicator (fun _ => 1 / (4 * δ))
  have hg : (fun z => g z * z ^ k) =
      (Ioc (c - δ) (c + δ)).indicator (fun z => 1 / (4 * δ) * z ^ k) := by
    ext z
    simp [g, indicator, ite_mul]
  have hI : Ioi (0 : ℝ) ∩ Ioc (c - δ) (c + δ) = Ioc (c - δ) (c + δ) :=
    inter_eq_self_of_subset_right fun z hz => lt_trans (sub_pos.mpr hc) hz.1
  rw [integral_law c hδ]
  change (∫ z, (fun x : ℝ => g x * x ^ k) |z|) = _
  rw [integral_comp_abs (f := fun x => g x * x ^ k), hg, setIntegral_indicator measurableSet_Ioc, hI, integral_const_mul,
    ← intervalIntegral.integral_of_le (by linarith : c - δ ≤ c + δ), integral_pow]

theorem probability (hδ : 0 < δ) (hc : δ < c) :
    IsProbabilityMeasure (law (twoIntervals c δ)) := by
  have he := moment hδ hc 0
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at he
  apply isProbabilityMeasure_iff_real.mpr
  rw [he]
  norm_num
  field_simp
  ring

theorem secondMoment (hδ : 0 < δ) (hc : δ < c) :
    (∫ x : ℝ, x ^ 2 ∂law (twoIntervals c δ)) = c ^ 2 + δ ^ 2 / 3 := by
  have he := moment hδ hc 2
  simp only [sq_abs] at he
  rw [he]
  norm_num
  field_simp
  ring

theorem mean_zero (c : ℝ) (hδ : 0 < δ) :
    (∫ z, z ∂law (twoIntervals c δ)) = 0 := by
  have hs := integral_neg_eq_self (fun z : ℝ => twoIntervals c δ z * z) volume
  simp only [← symmetric, mul_neg, integral_neg] at hs
  rw [integral_law c hδ]
  linarith only [hs]

private theorem entropy_factor (c δ : ℝ) :
    (fun z => twoIntervals c δ z * log (twoIntervals c δ z)) =
      fun z => twoIntervals c δ z * log (1 / (4 * δ)) := by
  ext z
  unfold twoIntervals indicator
  split <;> simp

theorem entropy_eq (hδ : 0 < δ) (hc : δ < c) :
    entropy (twoIntervals c δ) = log (4 * δ) := by
  have := probability hδ hc
  have hmass := integral_law c hδ (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hmass
  rw [entropy, entropy_factor, integral_mul_const, ← hmass, one_mul, one_div, log_inv, neg_neg]

theorem centeredDensity (hδ : 0 < δ) (hc : δ < c)
    (hv : c ^ 2 + δ ^ 2 / 3 = v ^ 2 / 3) :
    CenteredDensity v (twoIntervals c δ) := by
  have := probability hδ hc
  refine ⟨measurable c δ, nonneg c hδ, this, ?_, (secondMoment hδ hc).trans hv,
    mean_zero c hδ, ?_⟩
  · by_contra hn
    have he := secondMoment hδ hc
    rw [integral_undef hn] at he
    exact (show 0 < c ^ 2 + δ ^ 2 / 3 by positivity).ne he
  · have hi := integrable_const (μ := law (twoIntervals c δ)) (log (1 / (4 * δ)))
    rw [law, integrable_withDensity_iff_integrable_smul' (measurable c δ).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    rw [entropy_factor]
    simpa only [ENNReal.toReal_ofReal (nonneg c hδ _), smul_eq_mul] using hi

/-- The gap between the two intervals prevents log-concavity. -/
theorem not_logConcave (hδ : 0 < δ) (hc : δ < c) :
    ¬ ConcaveOn ℝ {z | 0 < twoIntervals c δ z} (fun z => log (twoIntervals c δ z)) := by
  have hp : 0 < twoIntervals c δ c := by
    rw [twoIntervals, abs_of_pos (hδ.trans hc),
      indicator_of_mem (show c ∈ Ioc (c - δ) (c + δ) from ⟨by linarith, by linarith⟩)]
    positivity
  have hn : 0 < twoIntervals c δ (-c) := by rwa [← symmetric]
  intro h
  have he : 0 < twoIntervals c δ ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • (-c)) :=
    h.1 hp hn (by norm_num) (by norm_num) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, mul_neg, add_neg_cancel, twoIntervals, abs_zero,
    indicator_of_notMem (show (0 : ℝ) ∉ Ioc (c - δ) (c + δ) from
      fun hz => (sub_pos.mpr hc).asymm hz.1)] at he
  exact lt_irrefl _ he


/-- Exact comparison from the introduction for a centered Gaussian input
with variance `s`. Its information diverges as the intervals shrink. -/
theorem gaussian_information_lower (hδ : 0 < δ) (hc : δ < c) {s : NNReal} (hs : 0 < s) :
    1 / 2 * log (2 * π * exp 1 * (s : ℝ)) - log (4 * δ) ≤
      (information (law (ProbabilityTheory.gaussianPDFReal 0 s))
        (law (twoIntervals c δ))).toReal := by
  have h := centeredDensity (v := √(3 * (c ^ 2 + δ ^ 2 / 3))) hδ hc
    (by rw [sq_sqrt (by positivity)]; ring)
  rw [← entropy_eq hδ hc, sub_le_iff_le_add,
    h.information_balance (gaussian_isNoise hs).centeredDensity, gaussian_entropy hs]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- With noise variance `v² / 3`, centering the positive interval at the
square root below gives the prescribed second moment. -/
theorem fixed_variance (hδ : 0 < δ) (hsmall : 2 * δ < v) :
    let c := √(v ^ 2 / 3 - δ ^ 2 / 3)
    δ < c ∧ CenteredDensity v (twoIntervals c δ) ∧
      entropy (twoIntervals c δ) = log (4 * δ) := by
  have hs : δ ^ 2 < v ^ 2 / 3 - δ ^ 2 / 3 := by
    nlinarith [pow_lt_pow_left₀ hsmall (by positivity) (by decide : (2 : ℕ) ≠ 0)]
  have hc := (lt_sqrt hδ.le).mpr hs
  refine ⟨hc, centeredDensity hδ hc ?_, entropy_eq hδ hc⟩
  rw [sq_sqrt ((sq_nonneg δ).trans hs.le), sub_add_cancel]

end twoIntervals

/-- Dropping log-concavity makes capacity unbounded for symmetric densities
with a fixed positive variance and a fixed positive power budget. -/
theorem two_intervals_unbounded {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (A : ℝ) :
    ∃ f : ℝ → ℝ, CenteredDensity v f ∧ (∀ z, f z = f (-z)) ∧
      A < (capacity u (law f)).toReal := by
  let B := 1 / 2 * log (2 * π * exp 1 * u) - A
  obtain ⟨δ, hδ, hd⟩ := exists_between (show 0 < min (v / 2) (exp B / 4) by positivity)
  have hsmall : 2 * δ < v := by linarith [(lt_min_iff.mp hd).1]
  obtain ⟨_, h, he⟩ := twoIntervals.fixed_variance hδ hsmall
  refine ⟨_, h, twoIntervals.symmetric _ _, ?_⟩
  have hlog : log (4 * δ) < B := (log_lt_iff_lt_exp (by positivity)).mpr
    (by linarith [(lt_min_iff.mp hd).2])
  have hcap := h.gaussian_lower hu
  rw [he] at hcap
  unfold B at hlog
  linarith only [hlog, hcap]

end UnifBest
