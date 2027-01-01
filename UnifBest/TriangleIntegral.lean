module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The triangular area in Proposition 8

The nonnegative integrand vanishes at and beyond the intersection of the
two lines. Truncating the integral earlier can only decrease the cost.
-/

public section

open MeasureTheory Set

namespace UnifBest

variable {a c l γ : ℝ}

private theorem triangle_cutoff (hl : 0 < l) (γ : ℝ) :
    (fun z : ℝ => max (γ - 2 * l * z) 0) =
      (Iic (γ / (2 * l))).indicator (fun z => γ - 2 * l * z) := by
  funext z
  by_cases hz : z ≤ γ / (2 * l)
  · rw [indicator_of_mem (mem_Iic.mpr hz)]
    exact max_eq_left (sub_nonneg.mpr ((le_div_iff₀' (by positivity)).mp hz))
  · rw [indicator_of_notMem (mt mem_Iic.mp hz)]
    exact max_eq_right (sub_nonpos.mpr ((div_lt_iff₀' (by positivity)).mp (lt_of_not_ge hz)).le)

theorem triangle_integrable (hl : 0 < l) (γ a : ℝ) :
    IntegrableOn (fun z => max (γ - 2 * l * z) 0) (Ioi a) := by
  rw [triangle_cutoff hl, integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
    inter_comm, Ioi_inter_Iic]
  exact (show Continuous (fun z : ℝ => γ - 2 * l * z) by fun_prop).integrableOn_Ioc

/-- The area is zero if the intersection is inside the plateau. -/
theorem triangle_area (hl : 0 < l) (γ a : ℝ) :
    (∫ z in Ioi a, max (γ - 2 * l * z) 0) = l * max (γ / (2 * l) - a) 0 ^ 2 := by
  rw [triangle_cutoff hl, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  rcases le_total a (γ / (2 * l)) with h | h
  · have hc : Continuous (fun z : ℝ => 2 * l * z) := by fun_prop
    rw [max_eq_left (sub_nonneg.mpr h), ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
    field_simp
    ring
  · rw [Ioc_eq_empty (not_lt.mpr h), max_eq_right (sub_nonpos.mpr h)]
    simp

/-- The exact squared triangle cost in (45). -/
theorem triangle_integral (hl : 0 < l) (hg : 0 < γ) :
    let w := γ / (2 * l)
    (∫ z in Ioi a, max (γ - 2 * l * z) 0) ^ 2 / 8 =
      γ ^ 2 * max (w - a) 0 ^ 4 / (32 * w ^ 2) := by
  dsimp only
  rw [triangle_area hl]
  field_simp
  ring

/-- The same bound for an arbitrary finite support endpoint. -/
theorem triangle_integral_le (hl : 0 < l) (hg : 0 < γ) :
    let w := γ / (2 * l)
    (∫ z in Ioc a c, max (γ - 2 * l * z) 0) ^ 2 / 8 ≤
      γ ^ 2 * max (w - a) 0 ^ 4 / (32 * w ^ 2) := by
  dsimp only
  rw [← triangle_integral (a := a) hl hg]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ioc (fun _ _ => le_max_right _ _))
  exact setIntegral_mono_set (triangle_integrable hl γ a)
    (ae_of_all _ fun _ => le_max_right _ _) (ae_of_all _ fun _ hx => hx.1)

end UnifBest
