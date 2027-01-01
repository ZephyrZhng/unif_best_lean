module

public import UnifBest.Model

/-!
# Statements for review

These definitions specify propositions to prove. They introduce no axioms
and supply no proofs of the two theorems.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace UnifBest

/-- Theorem 1 (`thm:cap`). The same law must be extremal at every positive
power, with uniqueness asserted separately at each power. -/
def CapacityStatement : Prop :=
  ∀ (u v : ℝ), 0 < u → 0 < v → ∀ f : ℝ → ℝ, IsNoise v f →
    capacity u (law f) ≤ capacity u (uniformLaw v) ∧
    (capacity u (law f) = capacity u (uniformLaw v) ↔ law f = uniformLaw v)

/-- Theorem 2 (`thm:entropy`). Equality in either one of the two inequalities
already determines the law up to the two stated alternatives. -/
def MomentStatement : Prop :=
  ∀ (v : ℝ), 0 < v → ∀ f : ℝ → ℝ, IsNoise v f →
    ∀ k : ℕ, (k = 1 ∨ k = 2) →
      absMoment f k ≤ interpolatedMoment f k ∧
      (absMoment f k = interpolatedMoment f k ↔
        law f = uniformLaw (scale f) ∨ law f = laplaceLaw (scale f))

/-- Additional obligations that justify real-valued operations in the paper.
These conclusions must be proved from the paper's hypotheses. -/
def RegularityStatement : Prop :=
  ∀ (v : ℝ), 0 < v → ∀ f : ℝ → ℝ, IsNoise v f →
    0 < peak f ∧ peak f < ⊤ ∧
    Integrable (fun z => f z * Real.log (f z)) (volume : Measure ℝ) ∧
    (∀ k : ℕ, (k = 1 ∨ k = 2) → Integrable (fun z : ℝ => |z| ^ k) (law f)) ∧
    ∀ u : ℝ, 0 < u → capacity u (law f) < ⊤ ∧ capacity u (uniformLaw v) < ⊤

end UnifBest
