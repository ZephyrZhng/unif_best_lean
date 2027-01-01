module

public import UnifBest.GaussianInput
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The high-power comparison for centered noise of finite entropy

A single Gaussian test gives the sum of information and output divergence
at any finite input power. Swapping two centered summands cancels the
output term. Neither argument uses symmetry or log-concavity.
-/

public section

open Real MeasureTheory InformationTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace UnifBest

/-- A centered probability density with prescribed variance and integrable
entropy integrand. -/
structure CenteredDensity (v : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ z, 0 ≤ f z
  probability : IsProbabilityMeasure (law f)
  finitePower : Integrable (fun z : ℝ => z ^ 2) (law f)
  secondMoment : (∫ z : ℝ, z ^ 2 ∂law f) = v ^ 2 / 3
  mean_zero : (∫ z : ℝ, z ∂law f) = 0
  integrable_entropy : Integrable (fun z => f z * log (f z))

variable {u v w : ℝ} {f g : ℝ → ℝ} {μ : Measure ℝ}

theorem IsNoise.centeredDensity (h : IsNoise v f) : CenteredDensity v f :=
  ⟨h.measurable, h.nonneg, h.probability, h.finitePower, h.secondMoment, h.mean_zero,
    h.integrable_entropy⟩

namespace CenteredDensity

variable (h : CenteredDensity v f)
include h

/-- The joint test-density computation for a possibly asymmetric density. -/
theorem klDiv_test [IsProbabilityMeasure μ] {q : ℝ → ℝ}
    (hq : Measurable q) (hpos : ∀ z, 0 < q z) (hp : IsProbabilityMeasure (law q))
    (hi : Integrable (fun p : ℝ × ℝ => log (q (p.1 + p.2))) (μ.prod (law f))) :
    klDiv (jointLaw μ (law f)) (μ.prod (law q)) < ⊤ ∧
    (klDiv (jointLaw μ (law f)) (μ.prod (law q))).toReal =
      -entropy f - ∫ p : ℝ × ℝ, log (q (p.1 + p.2)) ∂μ.prod (law f) :=
  klDiv_test_of_density h.measurable h.nonneg h.probability h.integrable_entropy hq hpos hp hi

/-- One Gaussian reference gives the upper bound at the total power
and the swap identity at any fixed reference variance. -/
private theorem gaussian_identity [IsProbabilityMeasure μ]
    (hi : Integrable (fun x => x ^ 2) μ) {s : ℝ≥0} (hs : 0 < s) :
    information μ (law f) < ⊤ ∧
    (information μ (law f)).toReal +
      (klDiv (outputLaw μ (law f)) (gaussianReal 0 s)).toReal =
      -entropy f + log (2 * π * s) / 2 +
        ((∫ x, x ^ 2 ∂μ) + v ^ 2 / 3) / (2 * s) := by
  let := h.probability
  obtain ⟨hi', hout⟩ := prod_secondMoment hi h.finitePower
  rw [h.mean_zero, mul_zero, add_zero, h.secondMoment] at hout
  obtain ⟨hq, hval⟩ := gaussian_test_expectation (Y := fun p : ℝ × ℝ => p.1 + p.2) hs hi'
  have hp : IsProbabilityMeasure (law (gaussianPDFReal 0 s)) := by
    rw [gaussian_test_law hs]
    infer_instance
  obtain ⟨ht, he⟩ := h.klDiv_test (measurable_gaussianPDFReal _ _)
    (fun y => gaussianPDFReal_pos _ _ y hs.ne') hp hq
  rw [golden_formula, ENNReal.add_lt_top] at ht
  refine ⟨ht.1, ?_⟩
  rw [golden_formula, ENNReal.toReal_add ht.1.ne ht.2.ne, gaussian_test_law hs,
    sub_eq_add_neg, hval, hout, ← add_assoc] at he
  exact he

private theorem capacity_bounds (hu : 0 < u) :
    capacity u (law f) < ⊤ ∧
      (capacity u (law f)).toReal ≤ (1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) -
        entropy f := by
  let s : ℝ≥0 := ⟨u + v ^ 2 / 3, by positivity⟩
  have hs : 0 < (s : ℝ) := by change 0 < u + v ^ 2 / 3; positivity
  let B := (1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) - entropy f
  have hinfo {μ : Measure ℝ} (ha : Admissible u μ) :
      information μ (law f) < ⊤ ∧ (information μ (law f)).toReal ≤ B := by
    let := ha.probability
    obtain ⟨ht, he⟩ := h.gaussian_identity ha.finitePower (NNReal.coe_pos.mp hs)
    have hle := (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq he
    have hpow : ((∫ x, x ^ 2 ∂μ) + v ^ 2 / 3) / (2 * (s : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      change _ ≤ 1 / 2 * (2 * (u + v ^ 2 / 3))
      linarith only [ha.power]
    refine ⟨ht, ?_⟩
    unfold B
    rw [show 2 * π * exp 1 * (u + v ^ 2 / 3) = 2 * π * s * exp 1 by
      change _ = 2 * π * (u + v ^ 2 / 3) * exp 1
      ring, log_mul (by positivity) (exp_pos _).ne', log_exp]
    linarith only [hle, hpow]
  have hb : capacity u (law f) ≤ ENNReal.ofReal B := by
    refine capacity_le_iff.mpr fun μ ha => ?_
    obtain ⟨ht, he⟩ := hinfo ha
    exact (ENNReal.ofReal_toReal ht.ne).symm.le.trans (ENNReal.ofReal_le_ofReal he)
  have hz := ENNReal.toReal_nonneg.trans (hinfo (admissible_zero hu.le)).2
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_le_of_le_ofReal hz hb⟩

theorem capacity_lt_top (hu : 0 < u) : capacity u (law f) < ⊤ :=
  (h.capacity_bounds hu).1

theorem capacity_gaussian (hu : 0 < u) :
    (capacity u (law f)).toReal ≤ (1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) -
      entropy f := (h.capacity_bounds hu).2

theorem information_balance (hg : CenteredDensity w g) :
    (information (law g) (law f)).toReal + entropy f =
      (information (law f) (law g)).toReal + entropy g := by
  let := h.probability
  let := hg.probability
  have hf' := (h.gaussian_identity hg.finitePower (s := 1) one_pos).2
  have hg' := (hg.gaussian_identity h.finitePower (s := 1) one_pos).2
  rw [hg.secondMoment] at hf'
  rw [h.secondMoment, outputLaw_comm, add_comm (v ^ 2 / 3)] at hg'
  linarith only [hf', hg']

/-- The lower bound from a centered Gaussian input with full power. -/
theorem gaussian_lower (hu : 0 < u) :
    (1 / 2) * log (2 * π * exp 1 * u) - entropy f ≤ (capacity u (law f)).toReal := by
  let s : ℝ≥0 := ⟨u, hu.le⟩
  have hs : 0 < s := NNReal.coe_pos.mp hu
  apply le_trans _ (ENNReal.toReal_mono (h.capacity_lt_top hu).ne
    (information_le_capacity (admissible_gaussian hs) (law f)))
  rw [sub_le_iff_le_add, h.information_balance (gaussian_isNoise hs).centeredDensity,
    gaussian_entropy hs]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

private theorem capacity_difference_le (hg : CenteredDensity v g) (hu : 0 < u) :
    (capacity u (law g)).toReal - (capacity u (law f)).toReal ≤
      entropy f - entropy g + (1 / 2) * log (1 + v ^ 2 / (3 * u)) := by
  have he : log (2 * π * exp 1 * (u + v ^ 2 / 3)) =
      log (2 * π * exp 1 * u) + log (1 + v ^ 2 / (3 * u)) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  linarith only [he, h.gaussian_lower hu, hg.capacity_gaussian hu]

/-- Equation (5) for any centered density satisfying the moment and
entropy integrability conditions. -/
theorem high_snr (hu : 0 < u) (hv : 0 < v) :
    let gap := (capacity u (uniformLaw v)).toReal - (capacity u (law f)).toReal
    let err := (1 / 2) * log (1 + v ^ 2 / (3 * u))
    entropy f - log (2 * v) - err ≤ gap ∧ gap ≤ entropy f - log (2 * v) + err := by
  have hun := uniformDensity_isNoise hv
  have hupp := h.capacity_difference_le hun.centeredDensity hu
  have hlow := hun.centeredDensity.capacity_difference_le h hu
  rw [hun.entropy_of_uniformLaw hv (law_uniformDensity v), law_uniformDensity] at hupp hlow
  exact ⟨by linarith only [hlow], hupp⟩

theorem capacity_gap_tendsto (hv : 0 < v) :
    Tendsto (fun u => (capacity u (uniformLaw v)).toReal - (capacity u (law f)).toReal)
      atTop (𝓝 (entropy f - log (2 * v))) := by
  have hp : Tendsto (fun u : ℝ => 3 * u) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).mpr tendsto_id
  have he : Tendsto (fun u => (1 / 2) * log (1 + v ^ 2 / (3 * u))) atTop (𝓝 0) := by
    simpa only [add_zero, log_one, mul_zero] using
      (((hp.const_div_atTop (v ^ 2)).const_add 1).log (by norm_num)).const_mul (1 / 2)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [Real.dist_eq, abs_sub_le_iff]
  obtain ⟨ha, hb⟩ := h.high_snr hu hv
  exact ⟨by linarith only [hb], by linarith only [ha]⟩

/-- A fixed noise of smaller entropy beats the uniform channel once
the power is sufficiently high. -/
theorem eventually_uniform_lt (hv : 0 < v) (he : entropy f < log (2 * v)) :
    ∀ᶠ u in atTop, capacity u (uniformLaw v) < capacity u (law f) := by
  filter_upwards [(h.capacity_gap_tendsto hv).eventually (gt_mem_nhds (sub_neg.mpr he)),
    eventually_gt_atTop 0] with u hgap hu
  exact (ENNReal.toReal_lt_toReal (uniform_capacity_lt_top hu hv).ne
    (h.capacity_lt_top hu).ne).mp (sub_neg.mp hgap)

end CenteredDensity

end UnifBest
