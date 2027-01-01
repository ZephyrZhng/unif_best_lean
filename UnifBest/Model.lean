module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Additive noise on the real line

The capacity in (2) is a supremum over laws. In particular, the input need
not have a density. We take the product with the noise law before forming
the output, so independence is built into the channel.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace UnifBest

/-- The measure with density `f`. The noise conditions below ensure unit mass. -/
def law (f : ℝ → ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (f z))

/-- The reference law in Theorem 1, with the paper's half-open interval. -/
def uniformLaw (v : ℝ) : Measure ℝ :=
  law (fun z => if -v ≤ z ∧ z < v then 1 / (2 * v) else 0)

/-- The centered Laplace law of scale `m` for `m > 0`. -/
def laplaceLaw (m : ℝ) : Measure ℝ :=
  law (fun z => Real.exp (-|z| / m) / (2 * m))

/-- Conditions on a representative of the noise density.
`ConcaveOn` includes convexity of the positivity set. Restricting the logarithm
to this set implements the convention in Section II even for compact support. -/
structure IsNoise (v : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ z, 0 ≤ f z
  probability : IsProbabilityMeasure (law f)
  symmetric : ∀ z, f z = f (-z)
  logConcave : ConcaveOn ℝ {z : ℝ | 0 < f z} (fun z => Real.log (f z))
  finitePower : Integrable (fun z : ℝ => z ^ 2) (law f)
  secondMoment : (∫ z : ℝ, z ^ 2 ∂(law f)) = v ^ 2 / 3

/-- Admissibility at power `u`. The integrability condition excludes infinite
second moments even though a nonintegrable real function has integral zero in Lean. -/
structure Admissible (u : ℝ) (μ : Measure ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  finitePower : Integrable (fun x : ℝ => x ^ 2) μ
  power : (∫ x : ℝ, x ^ 2 ∂μ) ≤ u

/-- Mutual information in nats, computed as relative entropy for (1). -/
def information (μ ν : Measure ℝ) : ℝ≥0∞ :=
  let joint := (μ.prod ν).map (fun p : ℝ × ℝ => (p.1, p.1 + p.2))
  let output := joint.map Prod.snd
  InformationTheory.klDiv joint (μ.prod output)

/-- Equation (2). Keep the extended value until finiteness has been proved. -/
def capacity (u : ℝ) (ν : Measure ℝ) : ℝ≥0∞ :=
  ⨆ μ : Measure ℝ, ⨆ _ : Admissible u μ, information μ ν

/-- The same essential supremum is used for the scale and the min-entropy. -/
def peak (f : ℝ → ℝ) : ℝ≥0∞ :=
  essSup (fun z => ENNReal.ofReal (f z)) (volume : Measure ℝ)

def scale (f : ℝ → ℝ) : ℝ :=
  1 / (2 * (peak f).toReal)

def minEntropy (f : ℝ → ℝ) : ℝ :=
  -Real.log (peak f).toReal

/-- The integrand vanishes at zeros of the density. -/
def entropy (f : ℝ → ℝ) : ℝ :=
  -(∫ z : ℝ, f z * Real.log (f z))

def absMoment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ z : ℝ, |z| ^ k ∂(law f)

/-- Geometric interpolation between the uniform and Laplace moments in (6). -/
def interpolatedMoment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  let m := scale f
  let a := entropy f - minEntropy f
  (m ^ k / ((k : ℝ) + 1)) ^ (1 - a) * ((k.factorial : ℝ) * m ^ k) ^ a

end UnifBest
