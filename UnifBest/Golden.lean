module

public import UnifBest.Basic
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# The golden formula for the additive channel

Disintegrate the joint law in the reverse order, conditioning on the
output. The KL chain rule then separates the divergence of the output
from the mutual information. All three divergences may be infinite.
-/

@[expose] public section

open MeasureTheory InformationTheory ProbabilityTheory

noncomputable section

namespace UnifBest

def jointLaw (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (μ.prod ν).map (fun p => (p.1, p.1 + p.2))

def outputLaw (μ ν : Measure ℝ) : Measure ℝ := (jointLaw μ ν).snd

instance jointLaw_probability (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (jointLaw μ ν) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

instance outputLaw_probability (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (outputLaw μ ν) := by
  unfold outputLaw
  infer_instance

theorem klDiv_swap (ρ σ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] :
    klDiv (ρ.map Prod.swap) (σ.map Prod.swap) = klDiv ρ σ := by
  refine le_antisymm (klDiv_map_le _ _ measurable_swap) ?_
  have h := klDiv_map_le (ρ.map Prod.swap) (σ.map Prod.swap) measurable_swap
  rwa [Measure.map_map measurable_swap measurable_swap,
    Measure.map_map measurable_swap measurable_swap, show (Prod.swap ∘ Prod.swap : ℝ × ℝ → ℝ × ℝ) = id from rfl,
    Measure.map_id, Measure.map_id] at h

/-- Chain rule in output-first order for an arbitrary test law. -/
theorem golden_formula (μ ν τ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] :
    klDiv (jointLaw μ ν) (μ.prod τ) = information μ ν + klDiv (outputLaw μ ν) τ := by
  let ρ := (jointLaw μ ν).map Prod.swap
  have h := klDiv_compProd_eq_add ρ.fst τ ρ.condKernel (Kernel.const ℝ μ)
  rw [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const] at h
  have he : ρ.fst = outputLaw μ ν := Measure.fst_map_swap
  rw [he, add_comm] at h
  change klDiv (jointLaw μ ν) (μ.prod τ) =
    klDiv (jointLaw μ ν) (μ.prod (outputLaw μ ν)) + _
  rw [← klDiv_swap (jointLaw μ ν) (μ.prod τ),
    ← klDiv_swap (jointLaw μ ν) (μ.prod (outputLaw μ ν)), Measure.prod_swap, Measure.prod_swap]
  exact h

theorem information_le_klDiv (μ ν τ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] :
    information μ ν ≤ klDiv (jointLaw μ ν) (μ.prod τ) := by
  rw [golden_formula]
  exact le_self_add

end UnifBest
