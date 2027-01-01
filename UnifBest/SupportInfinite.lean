module

public import UnifBest.ShiftCertificate
public import UnifBest.SupportPotential
import UnifBest.ShiftOrder
import UnifBest.TiltCost

/-!
# The support comparison on the entire real line

For (39) with infinite support, tilt the noise density by the bounded
correction to its potential. The corrected test is increasing in the
radius, so a shift can only increase its expectation. Hoeffding's lemma
bounds the cost of normalizing the tilt.
-/

public section

open MeasureTheory Real Set Filter
open scoped NNReal Topology

namespace UnifBest

variable {f V B : ℝ → ℝ} {l A M : ℝ} {k : ℝ≥0}

private theorem radial_noise (hA : 0 < A) (hV : ContinuousOn V (Ici 0))
    (hm : MonotoneOn V (Ici 0)) (hf : ∀ z : ℝ, f z = A * exp (-V |z|))
    (hp : IsProbabilityMeasure (law f)) (hi : Integrable (fun z : ℝ => z ^ 2) (law f)) :
    BoundedNoise f := by
  have hc : Continuous (fun z : ℝ => V |z|) :=
    hV.comp_continuous continuous_abs (fun z => abs_nonneg z)
  refine ⟨?_, fun z => (hf z).symm ▸ mul_nonneg hA.le (exp_pos _).le,
    hp, ?_, hi, ?_⟩
  · rw [funext hf]
    exact (continuous_const.mul hc.neg.rexp).measurable
  · intro z
    rw [hf z, hf (-z), abs_neg]
  · intro z
    rw [hf z, hf 0, abs_zero]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (hm le_rfl (abs_nonneg z) (abs_nonneg z)))) hA.le

private theorem corrected_test_growth (hl : 0 < l) (hm : MonotoneOn V (Ici 0))
    (hB : ∀ t, 0 ≤ B t ∧ B t ≤ M)
    (hP : MonotoneOn (fun t => l * t ^ 2 + B t - V t + log A) (Ici 0)) :
    ∃ C : ℝ, ∀ t, 0 ≤ t →
      |l * t ^ 2 + B t - V t + log A| ≤ C * (1 + t ^ 2) := by
  have hM := (hB 0).1.trans (hB 0).2
  refine ⟨l + M + |log A - V 0|, fun t ht => abs_le.mpr ⟨?_, ?_⟩⟩
  · have he := hP le_rfl ht ht
    dsimp at he
    linarith only [he, neg_abs_le (log A - V 0), (hB 0).1, hl, hM,
      mul_nonneg (show 0 ≤ l + M + |log A - V 0| by positivity) (sq_nonneg t)]
  · linarith only [hm le_rfl ht ht, le_abs_self (log A - V 0), (hB t).2, hl,
      mul_nonneg (show 0 ≤ M + |log A - V 0| by positivity) (sq_nonneg t)]

/-- The potential of a plateau followed by an exponential tail is globally
Lipschitz, including at the end of the plateau. -/
theorem lipschitz_flat_potential {γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    LipschitzWith ⟨γ, hγ.le⟩ (fun t => γ * max (t - a) 0) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  change γ * max (x - a) 0 ≤ γ * max (y - a) 0 + γ * dist x y
  rw [← mul_add, Real.dist_eq]
  apply mul_le_mul_of_nonneg_left _ hγ.le
  exact max_le (by linarith only [le_max_left (y - a) 0, le_abs_self (x - y)])
    (add_nonneg (le_max_right _ _) (abs_nonneg _))

/-- For a plateau the excess-slope integral starts at the end of the
plateau. This also applies when the support is truncated on the right. -/
theorem integral_flat_potential {γ a : ℝ} {s : Set ℝ} (hl : 0 < l)
    (hs : MeasurableSet s) (hs' : s ⊆ Ici 0) :
    (∫ z in s, max (deriv (fun t => γ * max (t - a) 0) z - 2 * l * z) 0) =
      ∫ z in s ∩ Ioi a, max (γ - 2 * l * z) 0 := by
  rw [← setIntegral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs, Measure.ae_ne (volume.restrict s) a] with z hz hza
  rcases lt_or_gt_of_ne hza with h | h
  · have hd : HasDerivAt (fun t => γ * max (t - a) 0) 0 z := by
      apply (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [max_eq_right (sub_nonpos.mpr (le_of_lt ht)), mul_zero]
    rw [hd.deriv, indicator_of_notMem (mt mem_Ioi.mp h.not_gt)]
    exact max_eq_right (sub_nonpos.mpr (mul_nonneg (by positivity) (hs' hz)))
  · have hd : HasDerivAt (fun t => γ * max (t - a) 0) (γ * 1) z := by
      apply (((hasDerivAt_id' z).sub_const a).const_mul γ).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [max_eq_left (sub_nonneg.mpr (le_of_lt ht))]
    rw [hd.deriv, mul_one, indicator_of_mem (mem_Ioi.mpr h)]

/-- The infinite support case of Proposition 6, inequality (39). -/
theorem support_infinite (hl : 0 < l) (hA : 0 < A) (hV : LipschitzOnWith k V (Ici 0))
    (hm : MonotoneOn V (Ici 0)) (hf : ∀ z : ℝ, f z = A * exp (-V |z|))
    (hp : IsProbabilityMeasure (law f)) (hi : Integrable (fun z : ℝ => z ^ 2) (law f)) :
    penalizedCapacity l (law f) ≤
      (∫ z in Ioi (0 : ℝ), max (deriv V z - 2 * l * z) 0) ^ 2 / 8 := by
  let := hp
  have h := radial_noise hA hV.continuousOn hm hf hp hi
  obtain ⟨B, hcB, _, hB, _, hmB⟩ := exists_support_potential_unbounded hl hV
  let P (t : ℝ) := l * t ^ 2 + B t - V t + log A
  let T (y : ℝ) := f y * exp (B |y|)
  have hP : MonotoneOn P (Ici 0) := hmB.add_const (log A)
  obtain ⟨C, hC⟩ := corrected_test_growth hl hm hB hP
  have hbf : Continuous (fun z : ℝ => B |z|) := hcB.comp continuous_abs
  have hfpos (z : ℝ) : 0 < f z := by rw [hf]; positivity
  have hT (z : ℝ) : 0 < T z := mul_pos (hfpos z) (exp_pos _)
  have hTi : Integrable T := h.integrable.mul_bdd hbf.rexp.aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.mpr (hB |z|).2)
  have hlog (z : ℝ) : log (T z) = log (f z) + B |z| := by
    unfold T
    rw [log_mul (hfpos z).ne' (exp_pos _).ne', log_exp]
  refine h.shift_certificate (T := T) (D := fun y => P |y|) (C := C)
    (h.measurable.mul hbf.rexp.measurable) hT hTi ?_ ?_ ?_ ?_
  · intro z
    unfold P
    rw [hlog, hf, log_mul hA.ne' (exp_pos _).ne', log_exp, sq_abs]
    ring
  · intro y
    simpa only [P, sq_abs] using hC |y| (abs_nonneg y)
  · intro x
    have ha : AntitoneOn f (Ici 0) := by
      intro s hs t ht hst
      rw [hf t, hf s, abs_of_nonneg ht, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (hm hs ht hst))) hA.le
    have hi' : Integrable (fun z : ℝ => f |z|) := by simpa only [h.abs_eq] using h.integrable
    have hi₂ : Integrable (fun z : ℝ => f |z| * z ^ 2) := by
      simpa only [h.abs_eq] using h.integrable_mul_iff.mpr hi
    rw [← h.integral_mul, ← h.integral_mul]
    simpa only [h.abs_eq] using shift_order_real ha hP hi' hi₂ hC x
  · have he := (tilt_cost_zero (μ := law f) hbf.measurable.aemeasurable
      (ae_of_all _ fun z => hB |z|)).2
    simp_rw [hlog, sub_add_cancel_left]
    rw [integral_neg, show (∫ z, T z) = ∫ z, exp (B |z|) ∂law f from
      h.integral_mul (fun z => exp (B |z|))]
    linarith only [he]

/-- Exponential-tail specialization of (39) used by the infinite-support
case of Proposition 8. -/
theorem IsNoise.support_infinite_exponential {v t : ℝ} (h : IsNoise v f)
    (hl : 0 < l) (ht : 0 < t) (ht' : t ≤ 1) (hhalf : f 0 = 1 / 2)
    (hf : ∀ z : ℝ, 1 - t ≤ z → 2 * f z = exp (-(1 / t) * (z - (1 - t)))) :
    penalizedCapacity l (law f) ≤
      (∫ z in Ioi (1 - t), max (1 / t - 2 * l * z) 0) ^ 2 / 8 := by
  have ha := sub_nonneg.mpr ht'
  have hp := one_div_pos.mpr ht
  have hm : MonotoneOn (fun z => 1 / t * max (z - (1 - t)) 0) (Ici 0) := by
    intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hxy _) le_rfl) hp.le
  have he (z : ℝ) : f z = 1 / 2 * exp (-(1 / t * max (|z| - (1 - t)) 0)) := by
    rw [← h.abs_eq z]
    rcases le_total (1 - t) |z| with hz | hz
    · rw [max_eq_left (sub_nonneg.mpr hz), ← neg_mul, ← hf _ hz]
      ring
    · have he' := hf (1 - t) le_rfl
      rw [sub_self, mul_zero, exp_zero] at he'
      rw [max_eq_right (sub_nonpos.mpr hz), mul_zero, neg_zero, exp_zero, mul_one]
      linarith only [hhalf, he', h.le_zero |z|, h.antitoneOn (abs_nonneg z) ha hz]
  have hb := support_infinite hl (by norm_num : (0 : ℝ) < 1 / 2)
    (lipschitz_flat_potential hp (1 - t)).lipschitzOnWith hm he h.probability h.finitePower
  rwa [integral_flat_potential hl measurableSet_Ioi Ioi_subset_Ici_self, Ioi_inter_Ioi,
    max_eq_right ha] at hb

end UnifBest
