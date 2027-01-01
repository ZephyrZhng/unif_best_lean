module

public import UnifBest.DropSeries
public import UnifBest.Truncated

/-!
# The drop inequality for the normalized truncated exponential

We combine the explicit moments and the series estimates in Lemma 7.
The bounds transfer to any rate-one exponential random variable via
uniqueness of its law from the survival function.
-/

public section

namespace UnifBest

open MeasureTheory Real Set

/-- The two drop estimates (43) on the uniform level space. -/
theorem truncated_drop {b p : ℝ} (hb : 0 < b) (hp : p = 1 - exp (-b)) :
    max (p * (∫ r in Ioo (0 : ℝ) 1, truncated b r ^ 2) / 4)
      (p ^ 2 * (∫ r in Ioo (0 : ℝ) 1, truncated b r ^ 3) / 7) ≤
      1 - p ^ 2 * (∫ r in Ioo (0 : ℝ) 1, truncated b r ^ 3) / b ^ 2 := by
  rw [truncated_sq hb, truncated_cube hb, ← hp]
  exact drop_series hb hp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Ω → ℝ} (hE : Measurable E)
  (hs : ∀ y : ℝ, 0 ≤ y → μ {ω | y < E ω} = ENNReal.ofReal (exp (-y)))

include hE hs

/-- Any random variable with unit exponential survival has the same law
as the negative logarithm of a uniform random variable. -/
theorem map_eq_neg_log_of_survival :
    μ.map E = (volume.restrict (Ioo (0 : ℝ) 1)).map (fun r => -log r) := by
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := by
    constructor
    simp [ν]
  have hm : Measurable (fun r : ℝ => -log r) := measurable_id'.log.neg
  change μ.map E = ν.map (fun r => -log r)
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, Measure.map_apply hE measurableSet_Ioi,
    Measure.map_apply hm measurableSet_Ioi]
  change 1 - μ {ω | y < E ω} = 1 - ν {r | y < -log r}
  rcases le_total 0 y with hy | hy
  · rw [hs y hy, neg_log_survival hy]
  · have h₁ : μ {ω | 0 < E ω} = 1 := by simpa using hs 0 le_rfl
    have h₂ : ν {r | 0 < -log r} = 1 := by simpa [ν] using neg_log_survival (y := 0) le_rfl
    have h₃ : 1 ≤ μ {ω | y < E ω} :=
      h₁.ge.trans (measure_mono fun _ h => hy.trans_lt h)
    have h₄ : 1 ≤ ν {r | y < -log r} :=
      h₂.ge.trans (measure_mono fun _ h => hy.trans_lt h)
    rw [tsub_eq_zero_of_le h₃, tsub_eq_zero_of_le h₄]

/-- Transfer all moments of the normalized truncated waiting time to
the uniform level space. -/
theorem truncated_pow_of_survival {b p : ℝ} (hp : p = 1 - exp (-b)) (k : ℕ) :
    (∫ ω, (min (E ω) b / p) ^ k ∂μ) = ∫ r in Ioo (0 : ℝ) 1, truncated b r ^ k := by
  subst p
  let φ := fun x : ℝ => (min x b / (1 - exp (-b))) ^ k
  have hmφ : Measurable φ := by unfold φ; fun_prop
  have hm : Measurable (fun r : ℝ => -log r) := measurable_id'.log.neg
  change (∫ ω, φ (E ω) ∂μ) = ∫ r in Ioo (0 : ℝ) 1, φ (-log r)
  rw [← integral_map hE.aemeasurable hmφ.aestronglyMeasurable,
    map_eq_neg_log_of_survival hE hs, integral_map hm.aemeasurable hmφ.aestronglyMeasurable]

theorem integrable_truncated_pow_of_survival {b p : ℝ} (hb : 0 < b)
    (hp : p = 1 - exp (-b)) (k : ℕ) :
    Integrable (fun ω => (min (E ω) b / p) ^ k) μ := by
  subst p
  let φ := fun x : ℝ => (min x b / (1 - exp (-b))) ^ k
  have hmφ : Measurable φ := by unfold φ; fun_prop
  have hm : Measurable (fun r : ℝ => -log r) := measurable_id'.log.neg
  change Integrable (φ ∘ E) μ
  rw [← integrable_map_measure hmφ.aestronglyMeasurable hE.aemeasurable,
    map_eq_neg_log_of_survival hE hs, integrable_map_measure hmφ.aestronglyMeasurable
      hm.aemeasurable]
  exact integrable_truncated_pow hb k

/-- The two estimates in (43) for any rate-one exponential waiting time. -/
theorem truncated_drop_of_survival {b p : ℝ} (hb : 0 < b) (hp : p = 1 - exp (-b)) :
    max (p * (∫ ω, (min (E ω) b / p) ^ 2 ∂μ) / 4)
      (p ^ 2 * (∫ ω, (min (E ω) b / p) ^ 3 ∂μ) / 7) ≤
      1 - p ^ 2 * (∫ ω, (min (E ω) b / p) ^ 3 ∂μ) / b ^ 2 := by
  rw [truncated_pow_of_survival hE hs hp 2, truncated_pow_of_survival hE hs hp 3]
  exact truncated_drop hb hp

end UnifBest
