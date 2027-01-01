module

public import UnifBest.Regularity
public import UnifBest.Tail
import Mathlib.Tactic.Ring

/-!
# Differentiating the first two excess moments

Expanding the integrands into ordinary tail integrals avoids differentiating
under an improper integral. The variable-endpoint terms cancel, lowering
the moment order by one as required in the induction in (16).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace UnifBest.IsNoise

variable {v : ℝ} {f : ℝ → ℝ} {b : ℝ} {k : ℕ} (h : IsNoise v f)
include h

private theorem integrable_first : Integrable (fun y => f y * y) := by
  apply h.integrable_mul_iff.mpr
  refine (h.integrable_absMoment (Or.inl rfl)).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun x => by simp

private theorem integrable_second : Integrable (fun y => f y * y ^ 2) :=
  h.integrable_mul_iff.mpr h.finitePower

private theorem tailMoment_one :
    tailMoment f 1 = fun x => tail (fun y => f y * y) x - tail f x * x := by
  funext x
  simp only [tailMoment, pow_one, mul_sub, tail]
  rw [integral_sub h.integrable_first.integrableOn
    (h.integrable.mul_const x).integrableOn, integral_mul_const]

private theorem tailMoment_two :
    tailMoment f 2 = fun x => tail (fun y => f y * y ^ 2) x -
      tail (fun y => f y * y) x * (2 * x) + tail f x * x ^ 2 := by
  funext x
  have he (y : ℝ) : f y * (y - x) ^ 2 =
      f y * y ^ 2 - f y * y * (2 * x) + f y * x ^ 2 := by ring
  have hi := h.integrable_first.mul_const (2 * x)
  simp only [tailMoment, he, tail]
  have hsub : Integrable (fun y => f y * y ^ 2 - f y * y * (2 * x)) := h.integrable_second.sub hi
  rw [integral_add hsub.integrableOn
    (h.integrable.mul_const (x ^ 2)).integrableOn,
    integral_sub h.integrable_second.integrableOn hi.integrableOn,
    integral_mul_const, integral_mul_const]

theorem tailMoment_continuous (hk : k = 1 ∨ k = 2) : Continuous (tailMoment f k) := by
  have hc := tail_continuous h.integrable
  have hc' := tail_continuous h.integrable_first
  rcases hk with rfl | rfl
  · rw [h.tailMoment_one]
    exact hc'.sub (hc.mul continuous_id)
  · rw [h.tailMoment_two]
    exact ((tail_continuous h.integrable_second).sub
      (hc'.mul (continuous_const.mul continuous_id))).add (hc.mul (continuous_id.pow 2))

theorem tailMoment_one_deriv (hc : ContinuousAt f b) :
    HasDerivAt (tailMoment f 1) (-tail f b) b := by
  rw [h.tailMoment_one]
  have hd := tail_hasDerivAt h.integrable hc
  have hd' := tail_hasDerivAt h.integrable_first (hc.mul continuousAt_id)
  convert hd'.sub (hd.mul (hasDerivAt_id' b)) using 1
  ring

theorem tailMoment_two_deriv (hc : ContinuousAt f b) :
    HasDerivAt (tailMoment f 2) (-2 * tailMoment f 1 b) b := by
  rw [h.tailMoment_two, h.tailMoment_one]
  have hd := tail_hasDerivAt h.integrable hc
  have hd' := tail_hasDerivAt h.integrable_first (hc.mul continuousAt_id)
  have hd'' := tail_hasDerivAt h.integrable_second (hc.mul (continuousAt_id.pow 2))
  have hx := hasDerivAt_id' b
  convert (hd''.sub (hd'.mul (hx.const_mul 2))).add (hd.mul (hx.pow 2)) using 1
  simp only [Pi.pow_apply]
  ring

theorem tailMoment_nonneg (k : ℕ) (b : ℝ) : 0 ≤ tailMoment f k b :=
  setIntegral_nonneg measurableSet_Ioi fun y hy =>
    mul_nonneg (h.nonneg y) (pow_nonneg (sub_nonneg.mpr (le_of_lt hy)) k)

/-- The excess is bounded by the absolute value above any nonnegative threshold. -/
theorem tailMoment_le (hk : k = 1 ∨ k = 2) (hb : 0 ≤ b) :
    tailMoment f k b ≤ tail (fun y => f y * |y| ^ k) b := by
  have hi := h.integrable_mul_iff.mpr (h.integrable_absMoment hk)
  have hs (y : ℝ) (hy : y ∈ Ioi b) : 0 ≤ y - b := sub_nonneg.mpr (le_of_lt hy)
  have hle (y : ℝ) (hy : y ∈ Ioi b) : f y * (y - b) ^ k ≤ f y * |y| ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs y hy)
      ((sub_le_self y hb).trans (le_abs_self y)) k) (h.nonneg y)
  refine setIntegral_mono_on ?_ hi.integrableOn measurableSet_Ioi hle
  refine Integrable.mono_nonneg hi.integrableOn ?_ ?_ ?_
  · have := h.measurable
    fun_prop
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun y hy =>
      mul_nonneg (h.nonneg y) (pow_nonneg (hs y hy) k)
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle)

theorem tailMoment_tendsto_zero (hk : k = 1 ∨ k = 2) :
    Tendsto (tailMoment f k) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tail_tendsto_zero (fun y => f y * |y| ^ k))
    (Eventually.of_forall (h.tailMoment_nonneg k))
    ((eventually_ge_atTop 0).mono fun _ hb => h.tailMoment_le hk hb)

/-- A positive excess moment requires nonzero mass above the threshold. -/
theorem tail_pos_of_moment (_hb : 0 ≤ b) (hm : 0 < tailMoment f k b) : 0 < tail f b := by
  have ht : 0 ≤ tail f b := setIntegral_nonneg measurableSet_Ioi fun y _ => h.nonneg y
  apply ht.lt_of_ne
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg h.nonneg h.integrable.integrableOn).mp hz.symm
  apply hm.ne'
  unfold tailMoment
  rw [← integral_zero (μ := volume.restrict (Ioi b)) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  simp [hy]

end UnifBest.IsNoise
