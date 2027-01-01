module

public import UnifBest.SmallMultiplier
public import UnifBest.Residue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The Lagrange multiplier of the uniform channel

Compare two candidate outputs using the nonnegative integrand of the sum
of their two relative entropies. The periodic terms have identical averages,
leaving a strict comparison of second moments. Gaussian domination proves
continuity. At large multipliers the excess over the centered residue's
second moment tends to zero.
-/

public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace UnifBest

variable {v l a b : ℝ}

private theorem weighted_integral (hl : 0 < l) (hv : 0 < v) (F : ℝ → ℝ) :
    (∫ y, uniformTest l v y * F y) = ∫ y, F y ∂law (uniformTest l v) := by
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (uniformTest_measurable hl hv).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (uniformTest_pos hl hv _).le, smul_eq_mul]

private theorem weighted_integrable (hl : 0 < l) (hv : 0 < v) {F : ℝ → ℝ}
    (hF : Integrable F (law (uniformTest l v))) :
    Integrable (fun y => uniformTest l v y * F y) := by
  rw [law, integrable_withDensity_iff_integrable_smul'
    (uniformTest_measurable hl hv).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hF
  simpa only [ENNReal.toReal_ofReal (uniformTest_pos hl hv _).le, smul_eq_mul] using hF

private theorem weighted_sq_integral (hl : 0 < l) (hv : 0 < v) :
    (∫ y, uniformTest l v y * y ^ 2) = uniformQ l v := by
  rw [weighted_integral hl hv (fun y => y ^ 2), uniformTest_secondMoment hl hv]

private theorem theta_strict_zero (ha : 0 < a) (hab : a < b) (hv : 0 < v) :
    theta b v 0 < theta a v 0 := by
  apply Summable.tsum_lt_tsum (i := (1 : ℤ)) _ _ (theta_summable (ha.trans hab) hv 0)
    (theta_summable ha hv 0)
  · intro i
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab.le) (sq_nonneg _))
  · exact exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hab)
      (by norm_num; positivity))

private theorem test_strict_zero (ha : 0 < a) (hab : a < b) (hv : 0 < v) :
    uniformTest a v 0 < uniformTest b v 0 := by
  simp only [uniformTest, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero]
  exact one_div_lt_one_div_of_lt (mul_pos (mul_pos two_pos hv) (theta_pos (ha.trans hab) hv _))
    (mul_lt_mul_of_pos_left (theta_strict_zero ha hab hv) (mul_pos two_pos hv))

private theorem weighted_comparison (hl : 0 < l) (hv : 0 < v)
    {P : ℝ → ℝ} (hc : Continuous P) (hp : Function.Periodic P (2 * v)) (d : ℝ) :
    Integrable (fun y => uniformTest l v y * (d * y ^ 2 + P y)) ∧
    (∫ y, uniformTest l v y * (d * y ^ 2 + P y)) =
      d * uniformQ l v + (1 / (2 * v)) * ∫ s in -v..v, P s := by
  let := uniformTest_probability hl hv
  obtain ⟨M, hM⟩ := (hp.isBounded_of_continuous (mul_pos two_pos hv).ne' hc).exists_norm_le
  have hP : Integrable P (law (uniformTest l v)) :=
    (integrable_const M).mono' hc.aestronglyMeasurable (ae_of_all _ fun y => hM _ (mem_range_self y))
  have hd := (uniformTest_finitePower hl hv).const_mul d
  refine ⟨weighted_integrable hl hv (hd.add hP), ?_⟩
  rw [weighted_integral hl hv (fun y => d * y ^ 2 + P y), integral_add hd hP,
    integral_const_mul, uniformTest_secondMoment hl hv, uniformTest_integral_periodic hl hv hp hP]

/-- Strict monotonicity follows from the symmetric divergence of two
different output candidates. Their masses at the origin already differ. -/
theorem uniformQ_strictAntiOn (hv : 0 < v) : StrictAntiOn (fun l => uniformQ l v) (Ioi 0) := by
  intro a ha b hb hab
  have ha' := mem_Ioi.mp ha
  have hb' := mem_Ioi.mp hb
  let P := fun y => log (theta b v y) - log (theta a v y)
  have hc : Continuous P := ((theta_continuous hb' hv).log
    (fun y => (theta_pos hb' hv y).ne')).sub
      ((theta_continuous ha' hv).log (fun y => (theta_pos ha' hv y).ne'))
  have hp : Function.Periodic P (2 * v) := by
    intro y
    simp only [P, theta_periodic ha' hv y, theta_periodic hb' hv y]
  obtain ⟨hi, he⟩ := weighted_comparison ha' hv hc hp (b - a)
  obtain ⟨hi', he'⟩ := weighted_comparison hb' hv hc hp (b - a)
  let D := fun y => (uniformTest a v y - uniformTest b v y) *
    (log (uniformTest a v y) - log (uniformTest b v y))
  have hD : D = (fun y => uniformTest a v y * ((b - a) * y ^ 2 + P y) -
      uniformTest b v y * ((b - a) * y ^ 2 + P y)) := by
    funext y
    unfold D P
    rw [uniformTest_log ha' hv, uniformTest_log hb' hv, uniformLoss, uniformLoss]
    ring
  have hDc : Continuous D := by
    have hca := uniformTest_continuous ha' hv
    have hcb := uniformTest_continuous hb' hv
    exact (hca.sub hcb).mul ((hca.log (fun y => (uniformTest_pos ha' hv y).ne')).sub
      (hcb.log (fun y => (uniformTest_pos hb' hv y).ne')))
  have hnn : 0 ≤ D := by
    intro y
    rcases le_total (uniformTest a v y) (uniformTest b v y) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (log_le_log (uniformTest_pos ha' hv y) h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr
        (log_le_log (uniformTest_pos hb' hv y) h))
  have h0 := test_strict_zero ha' hab hv
  have hpos : 0 < D 0 := mul_pos_of_neg_of_neg (sub_neg.mpr h0)
    (sub_neg.mpr (log_lt_log (uniformTest_pos ha' hv 0) h0))
  have hDi : Integrable D := hD.symm ▸ hi.sub' hi'
  have h := integral_pos_of_integrable_nonneg_ne_zero hDc hDi hnn hpos.ne'
  rw [hD, integral_sub hi hi', he, he', add_sub_add_right_eq_sub, ← mul_sub] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (sub_nonneg.mpr hab.le))

private theorem residue_sq_bound (hv : 0 < v) (y : ℝ) : residue v y ^ 2 ≤ v ^ 2 := by
  have h := residue_mem hv y
  exact sq_le_sq' h.1 h.2.le

private theorem residue_sq_le (hv : 0 < v) (y : ℝ) : residue v y ^ 2 ≤ y ^ 2 := by
  rcases lt_or_ge |y| v with hy | hy
  · rw [residue_eq_self hv ⟨(abs_lt.mp hy).1.le, (abs_lt.mp hy).2⟩]
  · exact (residue_sq_bound hv y).trans (sq_le_sq.mpr ((abs_of_pos hv).le.trans hy))

/-- On each residue class the ratio to the central mass is exponential
in the excess squared displacement. -/
theorem uniformTest_at_residue (hl : 0 < l) (hv : 0 < v) (y : ℝ) :
    uniformTest l v y = uniformTest l v (residue v y) *
      exp (-l * (y ^ 2 - residue v y ^ 2)) := by
  obtain ⟨k, hk⟩ := ((residue_eq_iff hv).mp (rfl : residue v y = residue v y)).2
  have h : theta l v y = theta l v (residue v y) := by
    rw [← zsmul_eq_mul] at hk
    exact (congrArg (theta l v) hk).trans ((theta_periodic hl hv).zsmul k _)
  rw [uniformTest, uniformTest, h, div_mul_eq_mul_div, ← exp_add]
  ring_nf

private theorem test_bound_at_residue (hl : 0 < l) (hv : 0 < v) (y : ℝ) :
    uniformTest l v y ≤ (1 / (2 * v)) * exp (-l * (y ^ 2 - residue v y ^ 2)) := by
  rw [uniformTest_at_residue hl hv]
  exact mul_le_mul_of_nonneg_right (uniformTest_bound hl hv _) (exp_pos _).le

private noncomputable def envelope (a v y : ℝ) :=
  (1 / (2 * v) * exp (a * v ^ 2)) * (y ^ 2 * exp (-a * y ^ 2))

private theorem envelope_integrable (ha : 0 < a) (v : ℝ) : Integrable (envelope a v) := by
  have hi : Integrable (fun y => y ^ 2 * exp (-a * y ^ 2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)
  exact hi.const_mul _

private theorem envelope_bound (ha : 0 < a) (hal : a ≤ l) (hv : 0 < v) (y : ℝ) :
    uniformTest l v y * y ^ 2 ≤ envelope a v y := by
  have h : -l * (y ^ 2 - residue v y ^ 2) ≤ a * v ^ 2 + -a * y ^ 2 := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hal) (sub_nonneg.mpr (residue_sq_le hv y))
    have h₂ := mul_le_mul_of_nonneg_left (residue_sq_bound hv y) ha.le
    linarith only [h₁, h₂]
  have he := exp_le_exp.mpr h
  rw [exp_add] at he
  refine (mul_le_mul_of_nonneg_right (test_bound_at_residue (ha.trans_le hal) hv y)
    (sq_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 1 / (2 * v) by positivity)) (sq_nonneg y)).trans_eq (by unfold envelope; ring)

theorem uniformQ_continuousAt (hl : 0 < l) (hv : 0 < v) :
    ContinuousAt (fun t => uniformQ t v) l := by
  let F := fun t y => uniformTest t v y * y ^ 2
  have ht : ∀ᶠ t in 𝓝 l, l / 2 < t := eventually_gt_nhds (half_lt_self hl)
  have h : ContinuousAt (fun t => ∫ y, F t y) l := by
    refine continuousAt_of_dominated ?_ ?_ (envelope_integrable (half_pos hl) v) ?_
    · filter_upwards [ht] with t htl
      exact (uniformTest_second_integrable ((half_pos hl).trans htl) hv).aestronglyMeasurable
    · filter_upwards [ht] with t htl
      refine ae_of_all _ fun y => ?_
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg
        (uniformTest_pos ((half_pos hl).trans htl) hv y).le (sq_nonneg _))]
      exact envelope_bound (half_pos hl) htl.le hv y
    · refine ae_of_all _ fun y => ?_
      have hc := (theta_hasDerivAt hl hv y).continuousAt
      have hn : ContinuousAt (fun t : ℝ => exp (-t * y ^ 2)) l := by fun_prop
      exact (hn.div (continuousAt_const.mul hc)
        (mul_pos (mul_pos two_pos hv) (theta_pos hl hv y)).ne').mul continuousAt_const
  exact h.congr (ht.mono fun _ htl => weighted_sq_integral ((half_pos hl).trans htl) hv)

theorem uniformQ_continuousOn (hv : 0 < v) : ContinuousOn (fun l => uniformQ l v) (Ioi 0) :=
  fun _ hl => (uniformQ_continuousAt hl hv).continuousWithinAt

private theorem residue_sq_integrable (hl : 0 < l) (hv : 0 < v) :
    Integrable (fun y => residue v y ^ 2) (law (uniformTest l v)) := by
  refine (uniformTest_finitePower hl hv).mono'
    ((measurable_residue v).pow_const 2).aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact residue_sq_le hv y

/-- The centered representative has the second moment of uniform noise
under every candidate output. -/
theorem uniformTest_residue_sq (hl : 0 < l) (hv : 0 < v) :
    (∫ y, residue v y ^ 2 ∂law (uniformTest l v)) = v ^ 2 / 3 := by
  have hi := residue_sq_integrable hl hv
  have hp : Function.Periodic (fun y => residue v y ^ 2) (2 * v) :=
    (residue_periodic hv).comp (fun y => y ^ 2)
  rw [uniformTest_integral_periodic hl hv hp hi, ← integral_uniformLaw hv]
  have he : (fun y => residue v y ^ 2) =ᵐ[uniformLaw v] (fun y => |y| ^ 2) := by
    filter_upwards [uniformLaw_ae_mem v] with y hy
    rw [residue_eq_self hv hy, sq_abs]
  rw [integral_congr_ae he, integral_uniformLaw_abs_pow hv]
  norm_num

private theorem excess_integral (hl : 0 < l) (hv : 0 < v) :
    (∫ y, uniformTest l v y * (y ^ 2 - residue v y ^ 2)) = uniformQ l v - v ^ 2 / 3 := by
  have hi := residue_sq_integrable hl hv
  rw [weighted_integral hl hv (fun y => y ^ 2 - residue v y ^ 2),
    integral_sub (uniformTest_finitePower hl hv) hi, uniformTest_secondMoment hl hv,
    uniformTest_residue_sq hl hv]

private theorem excess_tendsto_zero (hv : 0 < v) (y : ℝ) :
    Tendsto (fun l => uniformTest l v y * (y ^ 2 - residue v y ^ 2)) atTop (𝓝 0) := by
  rcases (sub_nonneg.mpr (residue_sq_le hv y)).eq_or_lt with hz | hz
  · simp [← hz]
  have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hz)
  have ht : Tendsto (fun l => uniformTest l v y) atTop (𝓝 0) := by
    have hu := he.const_mul (1 / (2 * v))
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      ((eventually_gt_atTop 0).mono fun _ hl => (uniformTest_pos hl hv y).le)
      ((eventually_gt_atTop 0).mono fun _ hl => test_bound_at_residue hl hv y)
  simpa using ht.mul_const (y ^ 2 - residue v y ^ 2)

/-- At large multipliers the output power converges to that of the
uniform noise. The excess integrand vanishes even at ties between
two nearest representatives, so no exceptional points are needed. -/
theorem uniformQ_tendsto_atTop (hv : 0 < v) :
    Tendsto (fun l => uniformQ l v) atTop (𝓝 (v ^ 2 / 3)) := by
  let F := fun l y => uniformTest l v y * (y ^ 2 - residue v y ^ 2)
  have he : Tendsto (fun l => ∫ y, F l y) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (F := F) (f := fun _ => 0) (l := atTop) (μ := volume) (envelope 1 v)
    rw [integral_zero] at h
    refine h ?_ ?_ (envelope_integrable one_pos v) (ae_of_all _ (excess_tendsto_zero hv))
    · filter_upwards [eventually_gt_atTop 0] with l hl
      have hm := uniformTest_measurable hl hv
      have hr := measurable_residue v
      unfold F
      fun_prop
    · filter_upwards [eventually_ge_atTop 1] with l hl
      refine ae_of_all _ fun y => ?_
      have hh := (uniformTest_pos (zero_lt_one.trans_le hl) hv y).le
      unfold F
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg hh (sub_nonneg.mpr (residue_sq_le hv y)))]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hh).trans
        (envelope_bound one_pos hl hv y)
  have hh := he.add_const (v ^ 2 / 3)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact (congrArg (· + v ^ 2 / 3) (excess_integral hl hv)).trans (sub_add_cancel _ _)

/-- Existence and uniqueness of the multiplier in Lemma 3. -/
theorem uniformQ_unique {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃! l : ℝ, 0 < l ∧ uniformQ l v = u + v ^ 2 / 3 := by
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hQa⟩ := (hp.and
    ((uniformQ_tendsto_zero hv).eventually (eventually_ge_atTop (u + v ^ 2 / 3)))).exists
  have ht := (uniformQ_tendsto_atTop hv).eventually
    (eventually_lt_nhds (show v ^ 2 / 3 < u + v ^ 2 / 3 by linarith))
  obtain ⟨b, hab, hQb⟩ := ((eventually_ge_atTop a).and ht).exists
  have hc := (uniformQ_continuousOn hv).mono (show Icc a b ⊆ Ioi 0 from
    fun _ hx => lt_of_lt_of_le ha hx.1)
  obtain ⟨l, hl, hQ⟩ := intermediate_value_Icc' hab hc ⟨hQb.le, hQa⟩
  have hl' : 0 < l := lt_of_lt_of_le ha hl.1
  exact ⟨l, ⟨hl', hQ⟩, fun _ hm =>
    (uniformQ_strictAntiOn hv).injOn hm.1 hl' (hm.2.trans hQ.symm)⟩

end UnifBest
