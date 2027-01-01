module

public import UnifBest.Model

/-! # Elementary checks on the channel model -/

public section

open MeasureTheory
open scoped ENNReal

namespace UnifBest

/-- Changing a density on a null set preserves the noise law. -/
theorem law_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) : law f = law g :=
  withDensity_congr_ae (h.mono fun _ hz => congrArg ENNReal.ofReal hz)

/-- The half-open interval in the definition has an even density representative. -/
theorem uniformLaw_eq_symmetric (v : ℝ) :
    uniformLaw v = law (fun z => if |z| ≤ v then 1 / (2 * v) else 0) := by
  apply law_congr
  filter_upwards [Measure.ae_ne volume v] with z hz
  simp only [abs_le, le_iff_lt_or_eq (a := z) (b := v), hz, or_false]

/-- The input class is nonempty even at power zero. -/
theorem admissible_zero {u : ℝ} (hu : 0 ≤ u) : Admissible u (Measure.dirac 0) := by
  refine ⟨inferInstance, integrable_dirac ?_, ?_⟩
  · simp
  · simpa using hu

/-- Inputs with infinite second moment cannot enter the supremum. -/
theorem not_admissible_of_not_integrable {μ : Measure ℝ}
    (h : ¬ Integrable (fun x : ℝ => x ^ 2) μ) (u : ℝ) : ¬ Admissible u μ :=
  fun hμ => h hμ.finitePower

theorem information_le_capacity {μ : Measure ℝ} {u : ℝ}
    (hμ : Admissible u μ) (ν : Measure ℝ) : information μ ν ≤ capacity u ν :=
  le_iSup_of_le μ (le_iSup_of_le hμ le_rfl)

theorem capacity_le_iff {u : ℝ} {ν : Measure ℝ} {c : ℝ≥0∞} :
    capacity u ν ≤ c ↔ ∀ μ : Measure ℝ, Admissible u μ → information μ ν ≤ c := by
  simp only [capacity, iSup_le_iff]

theorem capacity_mono (ν : Measure ℝ) : Monotone (fun u => capacity u ν) := by
  intro u w huw
  apply capacity_le_iff.mpr
  intro μ hμ
  exact information_le_capacity ⟨hμ.probability, hμ.finitePower, hμ.power.trans huw⟩ ν

end UnifBest
