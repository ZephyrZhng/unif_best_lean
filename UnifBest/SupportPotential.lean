module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting the potentials for the support comparison

The excess of the slope of `V` over the quadratic slope gives the bounded
first correction in (42). On a finite interval, the second correction `H`
retains the positive part of the remaining slope after adding `K`.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace UnifBest

variable {c l : ℝ} {V K : ℝ → ℝ}

/-- Integral formula for every increment on the interval. -/
private def PrimitiveOn (c : ℝ) (F f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 c ∧
    ∀ x ∈ Icc 0 c, ∀ y ∈ Icc 0 c, (∫ z in x..y, f z) = F y - F x

namespace PrimitiveOn

variable {F G f g : ℝ → ℝ}

private theorem of_ac (h : AbsolutelyContinuousOnInterval F 0 c) :
    PrimitiveOn c F (deriv F) :=
  ⟨h.intervalIntegrable_deriv, fun _ hx _ hy =>
    (h.mono (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))).integral_deriv_eq_sub⟩

private theorem integral (hi : IntervalIntegrable f volume 0 c) :
    PrimitiveOn c (fun x => ∫ z in (0 : ℝ)..x, f z) f :=
  ⟨hi, fun _ hx _ hy => (intervalIntegral.integral_interval_sub_left
    (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hy)))
    (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hx)))).symm⟩

private theorem quadratic (l c : ℝ) :
    PrimitiveOn c (fun x => l * x ^ 2) (fun x => 2 * l * x) := by
  refine ⟨(by fun_prop : Continuous (fun x : ℝ => 2 * l * x)).intervalIntegrable _ _, ?_⟩
  intro x _ y _
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

private theorem subinterval (hf : PrimitiveOn c F f) {x y : ℝ}
    (hx : x ∈ Icc 0 c) (hy : y ∈ Icc 0 c) : IntervalIntegrable f volume x y :=
  hf.1.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))

private theorem add (hf : PrimitiveOn c F f) (hg : PrimitiveOn c G g) :
    PrimitiveOn c (fun x => F x + G x) (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun x hx y hy => ?_⟩
  rw [intervalIntegral.integral_add (hf.subinterval hx hy) (hg.subinterval hx hy),
    hf.2 x hx y hy, hg.2 x hx y hy]
  ring

private theorem sub (hf : PrimitiveOn c F f) (hg : PrimitiveOn c G g) :
    PrimitiveOn c (fun x => F x - G x) (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1, fun x hx y hy => ?_⟩
  rw [intervalIntegral.integral_sub (hf.subinterval hx hy) (hg.subinterval hx hy),
    hf.2 x hx y hy, hg.2 x hx y hy]
  ring

private theorem monotone (hf : PrimitiveOn c F f) (hn : ∀ x ∈ Ioo 0 c, 0 ≤ f x) :
    MonotoneOn F (Icc 0 c) := by
  intro x hx y hy hxy
  rw [← sub_nonneg, ← hf.2 x hx y hy, ← intervalIntegral.integral_zero (a := x) (b := y)]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hxy intervalIntegrable_const
    (hf.subinterval hx hy) fun z hz => hn z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩

end PrimitiveOn

private theorem intervalIntegrable_positive {f : ℝ → ℝ} (hc : 0 ≤ c)
    (hi : IntervalIntegrable f volume 0 c) :
    IntervalIntegrable (fun x => max (f x) 0) volume 0 c := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc] at hi ⊢
  exact hi.integrable.sup (integrable_zero _ _ _)

private theorem ac_of_sandwich (hc : 0 < c) (hl : 0 < l)
    (hK : AntitoneOn K (Icc 0 c)) (hL : MonotoneOn (fun x => l * x ^ 2 + K x) (Icc 0 c)) :
    AbsolutelyContinuousOnInterval K 0 c := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨2 * l * c, by positivity⟩)
  rw [uIcc_of_le hc.le]
  apply LipschitzOnWith.of_le_add_mul
  intro x hx y hy
  change K x ≤ K y + 2 * l * c * dist x y
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
    have ht : 0 ≤ l * (y - x) * (2 * c - (x + y)) :=
      mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hxy)) (by linarith only [hx.2, hy.2])
    have he := hL hx hy hxy
    dsimp at he
    linarith only [ht, he]
  · exact (hK hy hx hyx).trans (le_add_of_nonneg_right (by positivity))

private theorem slope_nonneg (hl : 0 < l)
    (hL : MonotoneOn (fun x => l * x ^ 2 + K x) (Icc 0 c))
    {x : ℝ} (hx : x ∈ Ioo 0 c) : 0 ≤ 2 * l * x + deriv K x := by
  by_cases hd : DifferentiableAt ℝ K x
  · have he : HasDerivAt (fun x => l * x ^ 2 + K x) (2 * l * x + deriv K x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul l).add hd.hasDerivAt using 1
      norm_num
      ring
    rw [← he.deriv, ← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hL.derivWithin_nonneg
  · rw [deriv_zero_of_not_differentiableAt hd, add_zero]
    exact mul_nonneg (by positivity) hx.1.le

/-- For finite support the two monotonicity assumptions on `K` already
imply its Lipschitz continuity. The correction `B` has the range in (39),
and the other four combinations needed in the comparison are monotone. -/
theorem exists_support_potentials (hc : 0 < c) (hl : 0 < l)
    (hV : AbsolutelyContinuousOnInterval V 0 c) (hm : MonotoneOn V (Icc 0 c))
    (hK : AntitoneOn K (Icc 0 c)) (hL : MonotoneOn (fun x => l * x ^ 2 + K x) (Icc 0 c)) :
    ∃ B H : ℝ → ℝ, ContinuousOn B (Icc 0 c) ∧ ContinuousOn H (Icc 0 c) ∧
      B 0 = 0 ∧ B c = (∫ z in Ioc (0 : ℝ) c, max (deriv V z - 2 * l * z) 0) ∧
      MonotoneOn B (Icc 0 c) ∧
      MonotoneOn (fun x => B x + H x - V x - K x) (Icc 0 c) ∧
      MonotoneOn H (Icc 0 c) ∧
      MonotoneOn (fun x => l * x ^ 2 + K x - H x) (Icc 0 c) ∧
      MonotoneOn (fun x => V x - B x - H x) (Icc 0 c) := by
  let b (x : ℝ) := max (deriv V x - 2 * l * x) 0
  let h (x : ℝ) := max (deriv V x - b x + deriv K x) 0
  let B (x : ℝ) := ∫ z in (0 : ℝ)..x, b z
  let H (x : ℝ) := ∫ z in (0 : ℝ)..x, h z
  have hq := PrimitiveOn.quadratic l c
  have hv := PrimitiveOn.of_ac hV
  have hk := PrimitiveOn.of_ac (ac_of_sandwich hc hl hK hL)
  have hb : PrimitiveOn c B b := PrimitiveOn.integral
    (intervalIntegrable_positive hc.le (hv.sub hq).1)
  have hh : PrimitiveOn c H h := PrimitiveOn.integral
    (intervalIntegrable_positive hc.le ((hv.sub hb).add hk).1)
  refine ⟨B, H, (hb.1.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn.mono
    Icc_subset_uIcc, (hh.1.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn.mono
    Icc_subset_uIcc, intervalIntegral.integral_same, intervalIntegral.integral_of_le hc.le,
    hb.monotone (fun _ _ => le_max_right _ _), ?_,
    hh.monotone (fun _ _ => le_max_right _ _), ?_, ?_⟩
  · apply (((hb.add hh).sub hv).sub hk).monotone
    intro x _
    dsimp [h]
    linarith only [le_max_left (deriv V x - b x + deriv K x) 0]
  · apply ((hq.add hk).sub hh).monotone
    intro x hx
    apply sub_nonneg.mpr
    apply max_le _ (slope_nonneg hl hL hx)
    have he : deriv V x - 2 * l * x ≤ b x := le_max_left _ _
    linarith only [he]
  · apply ((hv.sub hb).sub hh).monotone
    intro x hx
    have hn := Icc_mem_nhds hx.1 hx.2
    have hkv : deriv K x ≤ 0 := by
      rw [← derivWithin_of_mem_nhds hn]
      exact hK.derivWithin_nonpos
    have hvv : 0 ≤ deriv V x := by
      rw [← derivWithin_of_mem_nhds hn]
      exact hm.derivWithin_nonneg
    exact sub_nonneg.mpr (max_le (add_le_of_nonpos_right hkv)
      (sub_nonneg.mpr (max_le (sub_le_self _ (mul_nonneg (by positivity) hx.1.le)) hvv)))

variable {D : ℝ≥0}

private theorem ac_of_lipschitz (hc : 0 ≤ c) (hV : LipschitzOnWith D V (Ici 0)) :
    AbsolutelyContinuousOnInterval V 0 c := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := D)
  rw [uIcc_of_le hc]
  exact hV.mono Icc_subset_Ici_self

/-- A Lipschitz bound cuts off the excess slope at a finite radius. -/
theorem integrableOn_support_excess (hl : 0 < l) (hV : LipschitzOnWith D V (Ici 0)) :
    IntegrableOn (fun z => max (deriv V z - 2 * l * z) 0) (Ioi (0 : ℝ)) := by
  let d : ℝ := D / (2 * l)
  have hd : 0 ≤ d := by unfold d; positivity
  rw [← Ioc_union_Ioi_eq_Ioi hd]
  apply IntegrableOn.union
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
    exact intervalIntegrable_positive hd ((ac_of_lipschitz hd hV).intervalIntegrable_deriv.sub
      (PrimitiveOn.quadratic l d).1)
  · refine (integrableOn_congr_fun (g := fun _ => 0) ?_ measurableSet_Ioi).mpr integrableOn_zero
    intro x hx
    have he := norm_deriv_le_of_lipschitzOn (Ici_mem_nhds (hd.trans_lt hx)) hV
    have hu : deriv V x ≤ (D : ℝ) := (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at he)
    have hdx : (D : ℝ) < x * (2 * l) := (div_lt_iff₀ (by positivity)).mp hx
    exact max_eq_right (by linarith only [hu, hdx])

/-- For infinite support a single bounded correction suffices. It vanishes
to the left of zero and is continuous and nondecreasing on the entire line. -/
theorem exists_support_potential_unbounded (hl : 0 < l) (hV : LipschitzOnWith D V (Ici 0)) :
    ∃ B : ℝ → ℝ, Continuous B ∧ B 0 = 0 ∧
      (∀ x, 0 ≤ B x ∧ B x ≤ ∫ z in Ioi (0 : ℝ), max (deriv V z - 2 * l * z) 0) ∧
      Monotone B ∧ MonotoneOn (fun x => l * x ^ 2 + B x - V x) (Ici 0) := by
  let b (x : ℝ) := max (deriv V x - 2 * l * x) 0
  let B (x : ℝ) := ∫ z in Ioc (0 : ℝ) x, b z
  have hi : IntegrableOn b (Ioi 0) := integrableOn_support_excess hl hV
  have hn (x : ℝ) : 0 ≤ b x := le_max_right _ _
  refine ⟨B, ?_, by simp [B], fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · have he : B = fun x => ∫ z in (0 : ℝ)..x, (Ioi 0).indicator b z := by
      funext x
      unfold B
      rcases le_total 0 x with hx | hx
      · rw [intervalIntegral.integral_of_le hx, setIntegral_indicator measurableSet_Ioi,
          Ioc_inter_Ioi, max_self]
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx,
          setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hx,
          Ioc_eq_empty_of_le hx]
        simp
    rw [he]
    exact intervalIntegral.continuous_primitive
      (fun _ _ => ((integrable_indicator_iff measurableSet_Ioi).mpr hi).intervalIntegrable) 0
  · exact setIntegral_nonneg measurableSet_Ioc (fun z _ => hn z)
  · exact setIntegral_mono_set hi (ae_of_all _ hn) (Eventually.of_forall Ioc_subset_Ioi_self)
  · intro x y hxy
    exact setIntegral_mono_set (hi.mono_set Ioc_subset_Ioi_self)
      (ae_of_all _ hn) (Eventually.of_forall (Ioc_subset_Ioc_right hxy))
  · intro x hx y hy hxy
    have hb : IntervalIntegrable b volume 0 y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr (hi.mono_set Ioc_subset_Ioi_self)
    have hq := PrimitiveOn.quadratic l y
    have hv := PrimitiveOn.of_ac (ac_of_lipschitz hy hV)
    have hm := ((hq.add (PrimitiveOn.integral hb)).sub hv).monotone (by
      intro z _
      have he : deriv V z - 2 * l * z ≤ b z := le_max_left _ _
      linarith only [he])
    dsimp [B]
    rw [← intervalIntegral.integral_of_le (show 0 ≤ x from hx),
      ← intervalIntegral.integral_of_le (show 0 ≤ y from hy)]
    exact hm ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy

end UnifBest
