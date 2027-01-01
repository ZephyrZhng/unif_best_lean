module

public import UnifBest.Multiplier
public import UnifBest.ResidueEquality

/-!
# The attained uniform-channel solution

Zhang's earlier uniform-channel results are used through local proofs.
The CDF construction gives the output. Its second moment determines the
input power. Equality in the golden formula makes the dual bound exact.
-/

public section

open MeasureTheory InformationTheory Real
open scoped ENNReal

namespace UnifBest

variable {u v l : ℝ} {f : ℝ → ℝ}

theorem uniform_penalized (hl : 0 < l) (hv : 0 < v) :
    penalizedCapacity l (uniformLaw v) = uniformJ (l * v ^ 2) := by
  obtain ⟨μ, _, hout⟩ := uniform_output_attained hl hv
  exact penalized_uniform_of_output hl hv hout

/-- Equation (28). Both equalities hold for each positive multiplier. -/
theorem uniform_J (hl : 0 < l) (hv : 0 < v) :
    penalizedCapacity l (uniformLaw v) = (∫ z, uniformLoss l v z ∂uniformLaw v) ∧
    (∫ z, uniformLoss l v z ∂uniformLaw v) = uniformJ (l * v ^ 2) := by
  rw [uniformLoss_expectation hl hv, uniform_penalized hl hv]
  exact ⟨rfl, rfl⟩

theorem uniform_capacity_attained (hl : 0 < l) (hv : 0 < v)
    (he : uniformQ l v = u + v ^ 2 / 3) :
    (capacity u (uniformLaw v)).toReal = l * u + uniformJ (l * v ^ 2) ∧
    ∃ μ : Measure ℝ, Admissible u μ ∧ (∫ x, x ^ 2 ∂μ) = u ∧
      outputLaw μ (uniformLaw v) = law (uniformTest l v) ∧
      information μ (uniformLaw v) = capacity u (uniformLaw v) := by
  obtain ⟨μ, hp, hout⟩ := uniform_output_attained hl hv
  obtain ⟨hi, hpow⟩ := uniform_input_power hl hv hout
  have hu := add_right_cancel (hpow.trans he)
  have hm := (capacity_uniform_of_output hl hv hout he).2
  refine ⟨?_, μ, ⟨hp, hi, hu.le⟩, hu, hout, hm⟩
  have hI := uniform_attaining_info hl hv hout
  rwa [hm, hu, sub_eq_iff_eq_add'] at hI

/-- Lemma 3. Uniqueness is for the power equation alone, independent
of the formula for capacity. -/
theorem uniform_channel (hl : 0 < l) (hv : 0 < v) :
    penalizedCapacity l (uniformLaw v) = (∫ z, uniformLoss l v z ∂uniformLaw v) ∧
    (∫ z, uniformLoss l v z ∂uniformLaw v) = uniformJ (l * v ^ 2) ∧
    ∀ u : ℝ, 0 < u → (∃! t : ℝ, 0 < t ∧ uniformQ t v = u + v ^ 2 / 3) ∧
      ∀ t : ℝ, 0 < t → uniformQ t v = u + v ^ 2 / 3 →
        (capacity u (uniformLaw v)).toReal = t * u + uniformJ (t * v ^ 2) :=
  ⟨(uniform_J hl hv).1, (uniform_J hl hv).2, fun _ hu =>
    ⟨uniformQ_unique hu hv, fun _ ht he => (uniform_capacity_attained ht hv he).1⟩⟩

/-- Equivalence of (33) and (10) at any multiplier. -/
theorem IsNoise.goal_iff_target (h : IsNoise v f) (hl : 0 < l) (hv : 0 < v) :
    penalizedCapacity l (law f) < uniformJ (l * v ^ 2) ↔
      (klDiv (uniformLaw v) ((gaussianReference l).map (residue v))).toReal <
        entropy f - log (2 * v) + outputLoss l (law f) := by
  rw [← uniform_penalized hl hv, h.penalizedCapacity_lt_uniform_iff_residue hl hv]

/-- Inequality (33) for the full class of competitors. Its proof is
`strict_penalized_comparison` in `Localization`. -/
@[expose] def StrictPenalizedComparison : Prop :=
  ∀ l v : ℝ, 0 < l → 0 < v → ∀ f : ℝ → ℝ, IsNoise v f → law f ≠ uniformLaw v →
    penalizedCapacity l (law f) < uniformJ (l * v ^ 2)

/-- A strict comparison at the uniform channel's multiplier survives
the supremum over admissible inputs. -/
theorem IsNoise.capacity_lt_of_penalized (h : IsNoise v f) (hu : 0 < u) (hv : 0 < v)
    (hl : 0 < l) (he : uniformQ l v = u + v ^ 2 / 3)
    (hgoal : penalizedCapacity l (law f) < uniformJ (l * v ^ 2)) :
    capacity u (law f) < capacity u (uniformLaw v) := by
  have h0 := le_penalizedCapacity (admissible_zero hu.le).finitePower (h.penalizedValues_bddAbove hl)
  simp at h0
  have hn : 0 ≤ l * u + penalizedCapacity l (law f) :=
    add_nonneg (mul_nonneg hl.le hu.le) (ENNReal.toReal_nonneg.trans h0)
  apply (ENNReal.toReal_lt_toReal (h.capacity_lt_top hu hv).ne (uniform_capacity_lt_top hu hv).ne).mp
  rw [(uniform_capacity_attained hl hv he).1]
  exact (ENNReal.toReal_le_of_le_ofReal hn (h.capacity_le_penalizedCapacity hl u)).trans_lt
    (add_lt_add_right hgoal _)

/-- The last step of Theorem 1, conditional on (33) for all competitors. -/
theorem capacity_of_strict_penalized (hgoal : StrictPenalizedComparison) : CapacityStatement := by
  intro u v hu hv f h
  by_cases he : law f = uniformLaw v
  · simp only [he, le_refl, iff_self, and_self]
  obtain ⟨l, ⟨hl, hq⟩, _⟩ := uniformQ_unique hu hv
  have hlt := h.capacity_lt_of_penalized hu hv hl hq (hgoal l v hl hv f h he)
  exact ⟨hlt.le, iff_of_false hlt.ne he⟩

end UnifBest
