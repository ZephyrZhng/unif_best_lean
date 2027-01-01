module

public import UnifBest.Duality
import UnifBest.GaussianTest

/-!
# A dual certificate for bounded symmetric noise

The bound in (24) applies without log-concavity. Finite second moments of
input and noise suffice for the quadratic log-growth condition on the test.
-/

public section

open MeasureTheory

namespace UnifBest.BoundedNoise

variable {l c C : ℝ} {f q : ℝ → ℝ} {μ : Measure ℝ} (h : BoundedNoise f)
include h

/-- Test densities in the manuscript have at most quadratic log-growth. -/
theorem integrable_log_test [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x ^ 2) μ) (hq : Measurable q)
    (hg : ∀ y, |Real.log (q y)| ≤ C * (1 + y ^ 2)) :
    Integrable (fun p : ℝ × ℝ => Real.log (q (p.1 + p.2))) (μ.prod (law f)) := by
  let := h.probability
  have hY := (prod_secondMoment hμ h.finitePower).1
  refine (((integrable_const (1 : ℝ)).add hY).const_mul C).mono'
    ((hq.comp (measurable_fst.add measurable_snd)).log.aestronglyMeasurable) ?_
  exact ae_of_all _ fun p => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hg (p.1 + p.2)

/-- Fubini step in (24), before taking the supremum over inputs. -/
theorem information_sub_power_le [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x ^ 2) μ) (hq : Measurable q) (hpos : ∀ z, 0 < q z)
    (hp : IsProbabilityMeasure (law q))
    (hi : Integrable (fun p : ℝ × ℝ => Real.log (q (p.1 + p.2))) (μ.prod (law f)))
    (hc : ∀ x, symbolCost l f q x ≤ c) :
    (information μ (law f)).toReal - l * (∫ x, x ^ 2 ∂μ) ≤ c := by
  obtain ⟨hint, he⟩ := IsNoise.symbolCost_integral l h.probability hμ hi
  calc
    _ ≤ ∫ x, symbolCost l f q x ∂μ := by
      rw [he]
      exact sub_le_sub (h.information_le_test hq hpos hp hi) le_rfl
    _ ≤ ∫ _ : ℝ, c ∂μ := integral_mono hint (integrable_const _) hc
    _ = c := by simp

/-- A finite dual certificate, valid simultaneously for all finite-power inputs. -/
theorem penalizedCapacity_le_of_test
    (hq : Measurable q) (hpos : ∀ z, 0 < q z) (hp : IsProbabilityMeasure (law q))
    (hg : ∀ y, |Real.log (q y)| ≤ C * (1 + y ^ 2))
    (hc : ∀ x, symbolCost l f q x ≤ c) :
    penalizedCapacity l (law f) ≤ c := by
  apply penalizedCapacity_le
  intro μ hprob hμ
  exact h.information_sub_power_le hμ hq hpos hp (h.integrable_log_test hμ hq hg) hc

end UnifBest.BoundedNoise
