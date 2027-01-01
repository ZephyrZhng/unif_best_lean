module

public import UnifBest.Theta
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Escape of the uniform-channel test law as the multiplier goes to zero

At each fixed output point the normalizing series eventually exceeds
every finite bound. The density is bounded by the reciprocal period,
so the mass of each bounded interval vanishes. This forces the second
moment to diverge, giving the small-multiplier limit in Zhang's Lemma 3.
-/

public section

open MeasureTheory Real Set Filter Topology

namespace UnifBest

variable {v l : ℝ}

theorem theta_tendsto_zero (hv : 0 < v) (y : ℝ) :
    Tendsto (fun l => theta l v y) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt b
  let S := (Finset.range n).map ⟨fun k : ℕ => (k : ℤ), Int.ofNat_injective⟩
  have hc : Continuous (fun t : ℝ => ∑ k ∈ S, exp (-t * (y + 2 * (k : ℝ) * v) ^ 2)) :=
    continuous_finsetSum _ fun k _ => by fun_prop
  have hzero : b < ∑ k ∈ S, exp (-(0 : ℝ) * (y + 2 * (k : ℝ) * v) ^ 2) := by
    simpa [S] using hn
  filter_upwards [(hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (lt_mem_nhds hzero),
    self_mem_nhdsWithin] with t ht ht'
  exact ht.le.trans ((theta_summable ht' hv y).sum_le_tsum S fun _ _ => (exp_pos _).le)

theorem uniformTest_bound (hl : 0 < l) (hv : 0 < v) (y : ℝ) :
    uniformTest l v y ≤ 1 / (2 * v) := by
  have h := (theta_summable hl hv y).le_tsum (0 : ℤ) (fun _ _ => (exp_pos _).le)
  have ht := theta_pos hl hv y
  rw [uniformTest]
  field_simp
  simpa [theta] using h

theorem uniformTest_escape (hv : 0 < v) (R : ℝ) :
    Tendsto (fun l => ∫ y in Icc (-R) R, uniformTest l v y) (𝓝[>] 0) (𝓝 0) := by
  have hl : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l := self_mem_nhdsWithin
  have he (y : ℝ) : Tendsto (fun l => uniformTest l v y) (𝓝[>] 0) (𝓝 0) := by
    have hn : Continuous (fun l : ℝ => exp (-l * y ^ 2)) := by fun_prop
    exact (hn.continuousWithinAt (s := Ioi 0) (x := 0)).div_atTop
      ((tendsto_const_mul_atTop_of_pos (mul_pos two_pos hv)).mpr (theta_tendsto_zero hv y))
  have hb : IntegrableOn (fun _ : ℝ => 1 / (2 * v)) (Icc (-R) R) := integrableOn_const
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (F := fun l => uniformTest l v) (f := fun _ => 0) _
    (hl.mono fun _ hl => (uniformTest_measurable hl hv).aestronglyMeasurable)
    (hl.mono fun _ hl => ae_of_all _ fun y => by
      rw [norm_eq_abs, abs_of_pos (uniformTest_pos hl hv y)]
      exact uniformTest_bound hl hv y) hb (ae_of_all _ he)

theorem uniformQ_tendsto_zero (hv : 0 < v) :
    Tendsto (fun l => uniformQ l v) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let R := |b| + 1
  have hr : 0 < R := by unfold R; positivity
  have hb : b ≤ R ^ 2 / 2 := by
    unfold R
    nlinarith [sq_nonneg |b|, le_abs_self b]
  filter_upwards [(uniformTest_escape hv R).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), self_mem_nhdsWithin] with l hm hl
  have hi := uniformTest_integrable hl hv
  have hp := uniformTest_second_integrable hl hv
  have hle : (fun y => R ^ 2 * (uniformTest l v y -
      (Icc (-R) R).indicator (uniformTest l v) y)) ≤
      fun y => uniformTest l v y * y ^ 2 := by
    intro y
    dsimp only
    have hpos := uniformTest_pos hl hv y
    by_cases hy : y ∈ Icc (-R) R
    · rw [indicator_of_mem hy, sub_self, mul_zero]
      exact mul_nonneg hpos.le (sq_nonneg _)
    rw [indicator_of_notMem hy, sub_zero, mul_comm]
    have hlt : R < |y| := lt_of_not_ge fun h => hy (abs_le.mp h)
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs y]) hpos.le
  have hbound := integral_mono ((hi.sub (hi.indicator measurableSet_Icc)).const_mul (R ^ 2)) hp hle
  simp only [Pi.sub_apply] at hbound
  rw [integral_const_mul, integral_sub hi (hi.indicator measurableSet_Icc),
    integral_indicator measurableSet_Icc, uniformTest_integral hl hv] at hbound
  rw [← uniformTest_secondMoment hl hv, law, integral_withDensity_eq_integral_toReal_smul
    (uniformTest_measurable hl hv).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (uniformTest_pos hl hv _).le]
  exact hb.trans ((show R ^ 2 / 2 ≤ R ^ 2 * (1 - ∫ y in Icc (-R) R, uniformTest l v y) by
    nlinarith [mul_le_mul_of_nonneg_left hm.le (sq_nonneg R)]).trans hbound)

end UnifBest
