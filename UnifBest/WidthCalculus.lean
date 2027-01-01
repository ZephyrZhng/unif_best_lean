module

public import UnifBest.Lambert
public import UnifBest.UniformChannel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Integrating the derivative estimates in Lemma 5

Cauchy's mean value theorem in the reciprocal and logarithmic coordinates
gives the finite width estimates (35). We keep strictness at infinity
by applying the finite lower bound on an initial subinterval.
-/

public section

open Real Set Filter
open scoped Topology

namespace UnifBest

section Width

variable {J : ℝ → ℝ} {ρ z : ℝ}
    (hJ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ J r ∧
      1 / 5 * min r 1 < -(r ^ 2) * deriv J r ∧
      -(r ^ 2) * deriv J r ≤ min (r / 2) (π ^ 2 / 48))

private theorem width_factor (hρ : 0 < ρ) :
    1 / 5 * min ρ 1 * (1 / ρ) = 1 / (5 * max 1 ρ) := by
  have he : min ρ 1 * max 1 ρ = ρ := by
    rw [max_comm, min_mul_max, mul_one]
  field_simp
  exact he

include hJ

private theorem width_mvt (hρ : 0 < ρ) (hz : ρ < z) (g g' : ℝ → ℝ)
    (hg : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x) :
    ∃ c ∈ Ioo ρ z, (g z - g ρ) * deriv J c = (J z - J ρ) * g' c :=
  exists_ratio_hasDerivAt_eq_ratio_slope J (deriv J) hz
    (fun _ hx => (hJ _ (hρ.trans_le hx.1)).1.continuousAt.continuousWithinAt)
    (fun _ hx => (hJ _ (hρ.trans hx.1)).1.hasDerivAt) g g'
    (fun _ hx => (hg _ (hρ.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => hg _ (hρ.trans hx.1))

private theorem width_reciprocal (hρ : 0 < ρ) (hz : ρ < z) :
    1 / 5 * min ρ 1 * (1 / ρ - 1 / z) < J ρ - J z ∧
    J ρ - J z ≤ π ^ 2 / 48 * (1 / ρ - 1 / z) := by
  obtain ⟨c, hc, he⟩ := width_mvt hJ hρ hz (fun r => r⁻¹) (fun r => -(r ^ 2)⁻¹)
    (fun _ hr => hasDerivAt_inv hr.ne')
  have hcp := hρ.trans hc.1
  have hpos := sub_pos.mpr (one_div_lt_one_div_of_lt hρ hz)
  have heq : J ρ - J z = -(c ^ 2) * deriv J c * (1 / ρ - 1 / z) := by
    simp only [one_div]
    rw [show J ρ - J z = ((J z - J ρ) * -(c ^ 2)⁻¹) * c ^ 2 by field_simp; ring,
      ← he]
    ring
  obtain ⟨_, hl, hu⟩ := hJ c hcp
  rw [heq]
  have hl' := mul_le_mul_of_nonneg_left (min_le_min_right 1 hc.1.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 5)
  exact ⟨mul_lt_mul_of_pos_right (hl'.trans_lt hl) hpos,
    mul_le_mul_of_nonneg_right (hu.trans (min_le_right _ _)) hpos.le⟩

private theorem width_logarithmic (hρ : 0 < ρ) (hz : ρ < z) :
    J ρ - J z ≤ 1 / 2 * log (z / ρ) := by
  obtain ⟨c, hc, he⟩ := width_mvt hJ hρ hz log (fun r => r⁻¹)
    (fun _ hr => hasDerivAt_log hr.ne')
  have hcp := hρ.trans hc.1
  have hu := (hJ c hcp).2.2.trans (min_le_left _ _)
  have hu' : -c * deriv J c ≤ 1 / 2 := by
    apply le_of_mul_le_mul_left _ hcp
    linarith only [hu]
  have heq : J ρ - J z = -c * deriv J c * log (z / ρ) := by
    rw [log_div (hρ.trans hz).ne' hρ.ne',
      show J ρ - J z = -c * ((J z - J ρ) * c⁻¹) by field_simp; ring,
      ← he]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hu' (log_nonneg ((one_le_div hρ).mpr hz.le))

/-- The finite-width comparison (35) from the two-sided derivative estimate. -/
theorem width_change_of_deriv (hρ : 0 < ρ) (hz : ρ < z) :
    (1 - ρ / z) / (5 * max 1 ρ) < J ρ - J z ∧
    J ρ - J z ≤ min (1 / 2 * log (z / ρ)) (π ^ 2 / 48 * (1 / ρ - 1 / z)) := by
  obtain ⟨hl, hu⟩ := width_reciprocal hJ hρ hz
  refine ⟨?_, le_min (width_logarithmic hJ hρ hz) hu⟩
  calc
    _ = (1 - ρ / z) * (1 / 5 * min ρ 1 * (1 / ρ)) := by rw [width_factor hρ]; ring
    _ = 1 / 5 * min ρ 1 * (1 / ρ - 1 / z) := by field_simp
    _ < _ := hl

/-- The lower bound in the variables of the support comparison. -/
theorem width_change_scaled_of_deriv {l v c : ℝ} (hl : 0 < l) (hv : 0 < v) (hc : v < c) :
    (1 - v ^ 2 / c ^ 2) / (5 * max 1 (l * v ^ 2)) < J (l * v ^ 2) - J (l * c ^ 2) := by
  have hz := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hc hv.le (by decide : (2 : ℕ) ≠ 0)) hl
  simpa only [mul_div_mul_left _ _ hl.ne'] using
    (width_change_of_deriv hJ (by positivity) hz).1

private theorem width_limit (h₀ : Tendsto J atTop (𝓝 0)) (hρ : 0 < ρ) :
    1 / 5 * min ρ 1 * (1 / ρ) ≤ J ρ ∧ J ρ ≤ π ^ 2 / 48 * (1 / ρ) := by
  have ht : Tendsto (fun z => J ρ - J z) atTop (𝓝 (J ρ)) := by
    simpa using (tendsto_const_nhds (x := J ρ)).sub h₀
  have ht' : Tendsto (fun z : ℝ => 1 / ρ - 1 / z) atTop (𝓝 (1 / ρ)) := by
    simpa using (tendsto_const_nhds (x := 1 / ρ)).sub (tendsto_id.const_div_atTop (1 : ℝ))
  constructor
  · apply le_of_tendsto_of_tendsto (ht'.const_mul _) ht
    filter_upwards [eventually_gt_atTop ρ] with z hz
    exact (width_reciprocal hJ hρ hz).1.le
  · apply le_of_tendsto_of_tendsto ht (ht'.const_mul _)
    filter_upwards [eventually_gt_atTop ρ] with z hz
    exact (width_reciprocal hJ hρ hz).2

/-- The endpoint of (35) for infinite width. Strictness comes from the
finite interval from `ρ` to `ρ + 1`. -/
theorem width_change_infinite_of_deriv (h₀ : Tendsto J atTop (𝓝 0)) (hρ : 0 < ρ) :
    1 / (5 * max 1 ρ) < J ρ ∧ J ρ ≤ π ^ 2 / (48 * ρ) := by
  have hz : ρ < ρ + 1 := lt_add_one _
  have hz' := hρ.trans hz
  have hl := (width_reciprocal hJ hρ hz).1
  have hm : 1 / 5 * min ρ 1 * (1 / (ρ + 1)) ≤ J (ρ + 1) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_min_right 1 hz.le) (by norm_num : (0 : ℝ) ≤ 1 / 5))
      (by positivity)).trans (width_limit hJ h₀ hz').1
  rw [← width_factor hρ]
  exact ⟨by linarith only [hl, hm], (width_limit hJ h₀ hρ).2.trans_eq (by ring)⟩

end Width

/-- The geometric bound on the Lambert series makes its limit at infinity zero. -/
theorem lambert_tendsto_atTop : Tendsto lambert atTop (𝓝 0) := by
  have he := tendsto_exp_neg_atTop_nhds_zero
  refine squeeze_zero' ((eventually_gt_atTop 0).mono (fun _ hx => (lambert_pos hx).le))
    ((eventually_gt_atTop 0).mono (fun _ hx => lambert_le_exp hx)) ?_
  have h := he.div (((tendsto_const_nhds (x := (1 : ℝ))).sub he).pow 2) (by norm_num)
  rw [zero_div] at h
  exact h

/-- The spatial Jacobi formula gives the value zero at infinite width. -/
theorem uniformJ_tendsto_of_spatial
    (hsp : ∀ ρ : ℝ, 0 < ρ → uniformJ ρ = π ^ 2 / (48 * ρ) - lambert (8 * ρ)) :
    Tendsto uniformJ atTop (𝓝 0) := by
  have ht := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 48)).const_div_atTop (π ^ 2)
  have hu := lambert_tendsto_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8))
  have he := ht.sub hu
  rw [sub_zero] at he
  exact he.congr' ((eventually_gt_atTop 0).mono fun _ hx => (hsp _ hx).symm)

end UnifBest
