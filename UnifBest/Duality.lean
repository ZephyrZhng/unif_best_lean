module

public import UnifBest.TestDensity
import UnifBest.GaussianTest
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Penalized capacity and the dual bound

The input law may be singular. Finiteness of the second moment is imposed
before taking any real-valued power integral. The dual bounds are stated
first against an arbitrary finite upper bound on all the symbol costs.
-/

@[expose] public section

open MeasureTheory InformationTheory Set
open scoped ENNReal

noncomputable section

namespace UnifBest

/-- The values whose supremum defines (23). -/
def penalizedValues (l : ℝ) (ν : Measure ℝ) : Set ℝ :=
  {j | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable (fun x => x ^ 2) μ ∧
    (information μ ν).toReal - l * (∫ x, x ^ 2 ∂μ) = j}

/-- Equation (23), for channels where information is finite on all
finite-power inputs and the set of penalized values is bounded above. -/
def penalizedCapacity (l : ℝ) (ν : Measure ℝ) : ℝ := sSup (penalizedValues l ν)

theorem penalizedValues_nonempty (l : ℝ) (ν : Measure ℝ) : (penalizedValues l ν).Nonempty :=
  ⟨_, Measure.dirac 0, inferInstance, (admissible_zero le_rfl).finitePower, rfl⟩

theorem penalizedCapacity_le {l c : ℝ} {ν : Measure ℝ}
    (hc : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x => x ^ 2) μ →
      (information μ ν).toReal - l * (∫ x, x ^ 2 ∂μ) ≤ c) :
    penalizedCapacity l ν ≤ c := by
  apply csSup_le (penalizedValues_nonempty l ν)
  rintro _ ⟨μ, hp, hi, rfl⟩
  exact hc μ hp hi

theorem le_penalizedCapacity {l : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun x => x ^ 2) μ) (hb : BddAbove (penalizedValues l ν)) :
    (information μ ν).toReal - l * (∫ x, x ^ 2 ∂μ) ≤ penalizedCapacity l ν :=
  le_csSup hb ⟨μ, inferInstance, hi, rfl⟩

/-- Joint scaling of both input and noise is a deterministic map of the
joint and product laws, so data processing applies. -/
private theorem information_scale_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (d : ℝ) :
    information (μ.map (d * ·)) (ν.map (d * ·)) ≤ information μ ν := by
  let g := fun x : ℝ => d * x
  let T := Prod.map g g
  have hg : Measurable g := by unfold g; fun_prop
  have ht : Measurable T := hg.prodMap hg
  have hj : jointLaw (μ.map g) (ν.map g) = (jointLaw μ ν).map T := by
    unfold jointLaw
    rw [Measure.map_prod_map _ _ hg hg, Measure.map_map (by fun_prop) ht,
      Measure.map_map ht (by fun_prop)]
    congr 1
    funext p
    simp [T, g, mul_add]
  have ho : outputLaw (μ.map g) (ν.map g) = (outputLaw μ ν).map g := by
    unfold outputLaw
    rw [hj]
    change ((jointLaw μ ν).map T).map Prod.snd = ((jointLaw μ ν).map Prod.snd).map g
    rw [Measure.map_map measurable_snd ht, Measure.map_map hg measurable_snd]
    rfl
  change klDiv (jointLaw (μ.map g) (ν.map g))
    ((μ.map g).prod (outputLaw (μ.map g) (ν.map g))) ≤ _
  rw [hj, ho, Measure.map_prod_map _ _ hg hg]
  exact klDiv_map_le (jointLaw μ ν) (μ.prod (outputLaw μ ν)) ht

private theorem map_inv_scale (μ : Measure ℝ) {d : ℝ} (hd : 0 < d) :
    (μ.map (d * ·)).map (d⁻¹ * ·) = μ := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, inv_mul_cancel_left₀ hd.ne', Measure.map_id']

theorem information_scale (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {d : ℝ} (hd : 0 < d) :
    information (μ.map (d * ·)) (ν.map (d * ·)) = information μ ν := by
  have : IsProbabilityMeasure (μ.map (d * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure (ν.map (d * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine le_antisymm (information_scale_le μ ν d) ?_
  have h := information_scale_le (μ.map (d * ·)) (ν.map (d * ·)) d⁻¹
  rwa [map_inv_scale μ hd, map_inv_scale ν hd] at h

private theorem penalizedValues_scale_subset (l : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {d : ℝ} (hd : 0 < d) :
    penalizedValues (d ^ 2 * l) ν ⊆ penalizedValues l (ν.map (d * ·)) := by
  rintro _ ⟨μ, hp, hi, rfl⟩
  refine ⟨μ.map (d * ·), (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hp, ?_, ?_⟩
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, mul_pow] using hi.const_mul (d ^ 2)
  · rw [information_scale μ ν hd, integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_pow, integral_const_mul]
    ring

/-- Scaling after (23). The two sets of penalized values coincide before
taking the supremum, with inverse scaling giving the reverse inclusion. -/
theorem penalizedCapacity_scale (l : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {d : ℝ} (hd : 0 < d) :
    penalizedCapacity l (ν.map (d * ·)) = penalizedCapacity (d ^ 2 * l) ν := by
  have : IsProbabilityMeasure (ν.map (d * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h := penalizedValues_scale_subset (d ^ 2 * l) (ν.map (d * ·)) (inv_pos.mpr hd)
  rw [map_inv_scale ν hd, show d⁻¹ ^ 2 * (d ^ 2 * l) = l by field_simp] at h
  exact congrArg sSup (Subset.antisymm h (penalizedValues_scale_subset l ν hd))

/-- The right side of (24) before taking the supremum. The symbol is `x`. -/
def symbolCost (l : ℝ) (f q : ℝ → ℝ) (x : ℝ) : ℝ :=
  -entropy f - (∫ z, Real.log (q (x + z)) ∂law f) - l * x ^ 2

namespace IsNoise

variable {v l c C : ℝ} {f q : ℝ → ℝ} {μ : Measure ℝ} (h : IsNoise v f)
include h

/-- Test densities in the manuscript have at most quadratic log-growth. -/
theorem integrable_log_test [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x ^ 2) μ) (hq : Measurable q)
    (hg : ∀ y, |Real.log (q y)| ≤ C * (1 + y ^ 2)) :
    Integrable (fun p : ℝ × ℝ => Real.log (q (p.1 + p.2))) (μ.prod (law f)) := by
  let := h.probability
  have hY := (h.output_secondMoment hμ).1
  refine (((integrable_const (1 : ℝ)).add hY).const_mul C).mono' ((hq.comp (measurable_fst.add measurable_snd)).log.aestronglyMeasurable) ?_
  exact ae_of_all _ fun p => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hg (p.1 + p.2)

omit h in
theorem symbolCost_integral [IsProbabilityMeasure μ] (l : ℝ)
    (hf : IsProbabilityMeasure (law f)) (hμ : Integrable (fun x => x ^ 2) μ)
    (hi : Integrable (fun p : ℝ × ℝ => Real.log (q (p.1 + p.2))) (μ.prod (law f))) :
    Integrable (symbolCost l f q) μ ∧
    (∫ x, symbolCost l f q x ∂μ) =
      -entropy f - (∫ p : ℝ × ℝ, Real.log (q (p.1 + p.2)) ∂μ.prod (law f)) -
        l * (∫ x, x ^ 2 ∂μ) := by
  have hc := integrable_const (μ := μ) (-entropy f)
  have hlog := hi.integral_prod_left
  have hdiff : Integrable (fun x => -entropy f - (∫ z, Real.log (q (x + z)) ∂law f)) μ :=
    hc.sub hlog
  refine ⟨hdiff.sub (hμ.const_mul l), ?_⟩
  unfold symbolCost
  rw [integral_sub hdiff (hμ.const_mul l), integral_sub hc hlog, integral_const_mul,
    integral_prod _ hi, integral_const, probReal_univ, one_smul]

/-- Fubini step in (24), before taking the supremum over inputs. -/
theorem information_sub_power_le [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x ^ 2) μ) (hq : Measurable q) (hpos : ∀ z, 0 < q z)
    (hp : IsProbabilityMeasure (law q))
    (hi : Integrable (fun p : ℝ × ℝ => Real.log (q (p.1 + p.2))) (μ.prod (law f)))
    (hc : ∀ x, symbolCost l f q x ≤ c) :
    (information μ (law f)).toReal - l * (∫ x, x ^ 2 ∂μ) ≤ c := by
  obtain ⟨hint, he⟩ := symbolCost_integral l h.probability hμ hi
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

omit h in
private theorem klDiv_dirac (x : ℝ) (ν τ : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] :
    klDiv (jointLaw (Measure.dirac x) ν) ((Measure.dirac x).prod τ) =
      klDiv (ν.map (x + ·)) τ := by
  have hj : jointLaw (Measure.dirac x) ν = (ν.map (x + ·)).map (Prod.mk x) := by
    rw [jointLaw, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  refine le_antisymm ?_ ?_
  · rw [hj, Measure.dirac_prod]
    exact klDiv_map_le _ _ measurable_prodMk_left
  · have ht := klDiv_map_le (jointLaw (Measure.dirac x) ν)
      ((Measure.dirac x).prod τ) measurable_snd
    rw [hj, Measure.dirac_prod,
      Measure.map_map measurable_snd measurable_prodMk_left,
      Measure.map_map measurable_snd measurable_prodMk_left,
      show (Prod.snd ∘ Prod.mk x : ℝ → ℝ) = id from rfl, Measure.map_id, Measure.map_id] at ht
    rw [hj, Measure.dirac_prod]
    exact ht

/-- At each symbol the real-valued cost is a finite KL divergence minus
the power penalty. This is the golden formula at a point mass. -/
theorem symbolCost_eq (l : ℝ) (hq : Measurable q) (hpos : ∀ z, 0 < q z)
    (hp : IsProbabilityMeasure (law q)) (hg : ∀ y, |Real.log (q y)| ≤ C * (1 + y ^ 2))
    (x : ℝ) :
    klDiv ((law f).map (x + ·)) (law q) < ⊤ ∧
    symbolCost l f q x = (klDiv ((law f).map (x + ·)) (law q)).toReal - l * x ^ 2 := by
  let := h.probability
  have hi := h.integrable_log_test
    (μ := Measure.dirac x) (integrable_dirac (by simp)) hq hg
  have ht := h.klDiv_test hq hpos hp hi
  rw [klDiv_dirac, integral_prod _ hi, integral_dirac] at ht
  exact ⟨ht.1, congrArg (· - l * x ^ 2) ht.2.symm⟩

/-- Equation (24) with a finite supremum over symbols. -/
theorem penalizedCapacity_dual (l : ℝ) (hq : Measurable q) (hpos : ∀ z, 0 < q z)
    (hp : IsProbabilityMeasure (law q)) (hg : ∀ y, |Real.log (q y)| ≤ C * (1 + y ^ 2))
    (hb : BddAbove (Set.range fun x => (klDiv ((law f).map (x + ·)) (law q)).toReal - l * x ^ 2)) :
    penalizedCapacity l (law f) ≤
      sSup (Set.range fun x => (klDiv ((law f).map (x + ·)) (law q)).toReal - l * x ^ 2) := by
  apply h.penalizedCapacity_le_of_test hq hpos hp hg
  intro x
  rw [(h.symbolCost_eq l hq hpos hp hg x).2]
  exact le_csSup hb (Set.mem_range_self x)

open ProbabilityTheory Real
open scoped NNReal

/-- A fixed Gaussian test of variance `1 / (2*l)` cancels the entire input
power term. This certifies boundedness of the real supremum in (23). -/
theorem information_penalized_gaussian (hl : 0 < l) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x ^ 2) μ) :
    information μ (law f) < ⊤ ∧
    (information μ (law f)).toReal - l * (∫ x, x ^ 2 ∂μ) ≤
      -entropy f + log (2 * π * (1 / (2 * l))) / 2 + l * (v ^ 2 / 3) := by
  let := h.probability
  let s : ℝ≥0 := ⟨1 / (2 * l), by positivity⟩
  have hs : 0 < s := NNReal.coe_pos.mp (by change 0 < 1 / (2 * l); positivity)
  obtain ⟨hi, hpow⟩ := h.output_secondMoment hμ
  obtain ⟨hint, hval⟩ := gaussian_test_expectation
    (Y := fun p : ℝ × ℝ => p.1 + p.2) hs hi
  have hp : IsProbabilityMeasure (law (gaussianPDFReal 0 s)) := by
    rw [gaussian_test_law hs]
    infer_instance
  have htest := h.klDiv_test (measurable_gaussianPDFReal _ _)
    (fun y => gaussianPDFReal_pos _ _ y hs.ne') hp hint
  have hle := information_le_klDiv μ (law f) (law (gaussianPDFReal 0 s))
  refine ⟨hle.trans_lt htest.1, ?_⟩
  apply (sub_le_sub (ENNReal.toReal_mono htest.1.ne hle) le_rfl).trans
  rw [htest.2, sub_eq_add_neg (-entropy f), hval, hpow]
  change -entropy f + (log (2 * π * (1 / (2 * l))) / 2 +
    ((∫ x, x ^ 2 ∂μ) + v ^ 2 / 3) / (2 * (1 / (2 * l)))) - _ ≤ _
  apply le_of_eq
  field_simp
  ring

theorem penalizedValues_bddAbove (hl : 0 < l) : BddAbove (penalizedValues l (law f)) := by
  refine ⟨-entropy f + log (2 * π * (1 / (2 * l))) / 2 + l * (v ^ 2 / 3), ?_⟩
  rintro _ ⟨μ, hp, hi, rfl⟩
  exact (h.information_penalized_gaussian hl hi).2

/-- Return from the penalized problem to a fixed power budget. -/
theorem capacity_le_penalizedCapacity (hl : 0 < l) (u : ℝ) :
    capacity u (law f) ≤ ENNReal.ofReal (l * u + penalizedCapacity l (law f)) := by
  apply capacity_le_iff.mpr
  intro μ hμ
  let := hμ.probability
  have hi := (h.information_penalized_gaussian hl hμ.finitePower).1
  rw [← ENNReal.ofReal_toReal hi.ne]
  apply ENNReal.ofReal_le_ofReal
  have hb := le_penalizedCapacity hμ.finitePower (h.penalizedValues_bddAbove hl)
  linarith only [hb, mul_le_mul_of_nonneg_left hμ.power hl.le]

end IsNoise
end UnifBest
