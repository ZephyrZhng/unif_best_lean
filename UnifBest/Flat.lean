module

public import UnifBest.Radius
public import UnifBest.Plateau
public import UnifBest.Induction
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Moments of superlevel lengths beyond the plateau

This gives the tail-length representation (20), moment estimates (21)
and variance bound (22) by expanding the cube and using Jensen's inequality.
-/

public section

open Real MeasureTheory Set Filter

namespace UnifBest

/-- Jensen's inequality for the three weights in `eqn:flat`. -/
theorem flat_jensen {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    1 + 3 * t ^ 2 * (1 - t) * (2 ^ r - 1) + t ^ 3 * (6 ^ r - 1) ≤
      (1 + 3 * t ^ 2 + 2 * t ^ 3) ^ r := by
  let w : Fin 3 → ℝ := ![(1 - t) ^ 2 * (1 + 2 * t), 3 * t ^ 2 * (1 - t), t ^ 3]
  let p : Fin 3 → ℝ := ![1, 2, 6]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    have := sub_nonneg.mpr ht'
    intro i _
    fin_cases i <;> simp [w] <;> positivity
  have hw' : ∑ i, w i = 1 := by
    simp [Fin.sum_univ_three, w]
    ring
  have hp : ∀ i ∈ Finset.univ, p i ∈ Ici 0 := by
    intro i _
    fin_cases i <;> norm_num [p]
  have h := (Real.concaveOn_rpow hr hr').le_map_sum hw hw' hp
  simp [Fin.sum_univ_three, w, p] at h
  convert h using 1
  · ring
  · congr 1
    ring

namespace IsNoise

variable {v a : ℝ} {f : ℝ → ℝ} (h : IsNoise v f)
include h

theorem excessLength_eq (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1)
    (hfa : f a = f 0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    excessLength f a u = (radius f u - a) / (1 - a) := by
  have hr := h.plateau_le_radius hhalf ha hfa hu
  have hm := measurableSet_lt (measurable_const (a := u)) (h.measurable.const_mul 2)
  have hg : MeasurableSet {y | u < excessDensity f a y} := by
    have := h.measurable
    unfold excessDensity
    exact measurableSet_lt measurable_const (by fun_prop)
  let g := {z | u < 2 * f z}.indicator (fun _ => (1 : ℝ))
  have he := integral_rescale_Ioi g ha'
  have he' : (fun y => g (a + (1 - a) * y)) =
      {y | u < excessDensity f a y}.indicator (fun _ => (1 : ℝ)) := by
    ext y
    by_cases hy : u < 2 * f (a + (1 - a) * y)
    · unfold g
      rw [indicator_of_mem (show a + (1 - a) * y ∈ {z | u < 2 * f z} from hy),
        indicator_of_mem (show y ∈ {y | u < excessDensity f a y} from hy)]
    · unfold g
      rw [indicator_of_notMem (show a + (1 - a) * y ∉ {z | u < 2 * f z} from hy),
        indicator_of_notMem (show y ∉ {y | u < excessDensity f a y} from hy)]
  rw [he', setIntegral_indicator hg, setIntegral_const, smul_eq_mul, mul_one] at he
  have hi : Ioi a ∩ Icc (-radius f u) (radius f u) = Ioc a (radius f u) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx =>
      ⟨hx.1, (neg_nonpos.mpr (radius_nonneg f u)).trans (ha.trans hx.1.le), hx.2⟩⟩
  have hg' : (∫ z in Ioi a, g z) = radius f u - a := by
    unfold g
    rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
    have heq : (Ioi a ∩ {z | u < 2 * f z}) =ᵐ[volume]
        Ioi a ∩ Icc (-radius f u) (radius f u) := by
      filter_upwards [h.superlevel_ae_radius hu.1] with z hz
      exact and_congr_right fun _ => hz
    rw [measureReal_congr heq, hi, Real.volume_real_Ioc_of_le hr]
  rw [hg'] at he
  exact he

/-- First identity of `eqn:tailentropy`. Here `t = 1 - a`, and both lengths
use the same relative level `u`. -/
theorem radius_eq_excessLength (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1)
    (hfa : f a = f 0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    radius f u = a + (1 - a) * excessLength f a u := by
  rw [h.excessLength_eq hhalf ha ha' hfa hu, mul_div_cancel₀ _ (sub_pos.mpr ha').ne',
    add_sub_cancel]

theorem integrable_excessLength_pow (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1)
    (hfa : f a = f 0) {k : ℕ} (hk : k ≤ 2) :
    IntegrableOn (fun u => excessLength f a u ^ (k + 1)) (Ioo (0 : ℝ) 1) := by
  apply ((h.integrable_radius_excess hhalf ha hfa hk).integrable.div_const
    ((1 - a) ^ (k + 1))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [h.excessLength_eq hhalf ha ha' hfa hu, div_pow]

theorem excessLength_pow (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1)
    (hfa : f a = f 0) {k : ℕ} (hk : k ≤ 2) :
    (∫ u in Ioo (0 : ℝ) 1, excessLength f a u ^ (k + 1)) =
      2 * ((k : ℝ) + 1) * tailMoment f k a / (1 - a) ^ (k + 1) := by
  rw [← h.radius_excess hhalf ha hfa hk, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp
  rw [h.excessLength_eq hhalf ha ha' hfa hu, div_pow]

theorem excessLength_pow_le (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1)
    (hfa : f a = f 0) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    (∫ u in Ioo (0 : ℝ) 1, excessLength f a u ^ (k + 1)) ≤
      ((k+1).factorial : ℝ) ^ tailEntropy f a := by
  have ht := sub_pos.mpr ha'
  have he := h.plateau_mass hhalf ha hfa
  have hs : 0 < tail f a := by linarith
  have hp : 0 < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [h.excessLength_pow hhalf ha ha' hfa (by omega : k ≤ 2), div_le_iff₀ (pow_pos ht _),
    Real.rpow_def_of_pos hp, mul_comm (log _), pow_succ]
  have hh := h.tail_moment hk ha hs
  rw [momentMajorant, h.plateau_scale hhalf ha hfa] at hh
  calc
    _ ≤ 2 * (tail f a * (1 - a) ^ k * exp (tailEntropy f a * log (k + 1).factorial)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh two_pos.le
    _ = _ := by rw [← he]; ring

/-- The three estimates in `eqn:tailmoments`. -/
theorem excessLength_moments (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1)
    (hfa : f a = f 0) :
    (∫ u in Ioo (0 : ℝ) 1, excessLength f a u) = 1 ∧
    (∫ u in Ioo (0 : ℝ) 1, excessLength f a u ^ 2) ≤ 2 ^ tailEntropy f a ∧
    (∫ u in Ioo (0 : ℝ) 1, excessLength f a u ^ 3) ≤ 6 ^ tailEntropy f a := by
  refine ⟨?_, ?_, ?_⟩
  · have he := h.excessLength_pow hhalf ha ha' hfa (show 0 ≤ 2 by decide)
    have ht : 0 < 1 - a := sub_pos.mpr ha'
    have hm : tailMoment f 0 a = tail f a := by simp [tailMoment, tail]
    simpa only [hm, Nat.zero_add, pow_one, Nat.cast_zero, zero_add, mul_one,
      h.plateau_mass hhalf ha hfa, div_self ht.ne'] using he
  · have he := h.excessLength_pow_le hhalf ha ha' hfa (Or.inl rfl)
    norm_num [Nat.factorial] at he
    exact he
  · have he := h.excessLength_pow_le hhalf ha ha' hfa (Or.inr rfl)
    norm_num [Nat.factorial] at he
    exact he

private theorem radius_expansion (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1)
    (hfa : f a = f 0) :
    v ^ 2 = a ^ 3 + (3 * a ^ 2 * (1 - a)) * (∫ u in Ioo (0 : ℝ) 1, excessLength f a u) +
      (3 * a * (1 - a) ^ 2) * (∫ u in Ioo (0 : ℝ) 1, excessLength f a u ^ 2) +
      (1 - a) ^ 3 * (∫ u in Ioo (0 : ℝ) 1, excessLength f a u ^ 3) := by
  have := level_probability
  let A := 3 * a ^ 2 * (1 - a)
  let B := 3 * a * (1 - a) ^ 2
  let C := (1 - a) ^ 3
  have h₀ := integrable_const (μ := volume.restrict (Ioo (0 : ℝ) 1)) (a ^ 3)
  have h₁ : Integrable (fun u => excessLength f a u) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa using (h.integrable_excessLength_pow hhalf ha ha' hfa (show 0 ≤ 2 by decide)).integrable
  have h₂ := (h.integrable_excessLength_pow hhalf ha ha' hfa (show 1 ≤ 2 by decide)).integrable
  have h₃ := (h.integrable_excessLength_pow hhalf ha ha' hfa (show 2 ≤ 2 by decide)).integrable
  have hi : (∫ u in Ioo (0 : ℝ) 1, radius f u ^ 3) =
      ∫ u in Ioo (0 : ℝ) 1, a ^ 3 + A * excessLength f a u +
        B * excessLength f a u ^ 2 + C * excessLength f a u ^ 3 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    simp only [h.radius_eq_excessLength hhalf ha ha' hfa hu, A, B, C]
    ring
  norm_num at h₂ h₃
  rw [← h.radius_cube hhalf, hi, integral_add
    ((h₀.fun_add (h₁.const_mul A)).fun_add (h₂.const_mul B)) (h₃.const_mul C),
    integral_add (h₀.fun_add (h₁.const_mul A)) (h₂.const_mul B),
    integral_add h₀ (h₁.const_mul A), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Both inequalities in `eqn:flat`, valid at any threshold in the plateau
with positive mass remaining above it. -/
theorem flat (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1) (hfa : f a = f 0) :
    let t := 1 - a
    let r := tailEntropy f a
    let B := 1 + 3 * t ^ 2 * (1 - t) * (2 ^ r - 1) + t ^ 3 * (6 ^ r - 1)
    v ^ 2 ≤ B ∧ B ≤ (1 + 3 * t ^ 2 + 2 * t ^ 3) ^ r := by
  have ht := sub_pos.mpr ha'
  have hs : 0 < tail f a := by linarith [h.plateau_mass hhalf ha hfa]
  obtain ⟨hr, hr', _⟩ := h.tail_initial ha hs
  refine ⟨?_, flat_jensen ht.le (sub_le_self _ ha) hr hr'⟩
  obtain ⟨hx, hy, hz⟩ := h.excessLength_moments hhalf ha ha' hfa
  rw [h.radius_expansion hhalf ha ha' hfa, hx]
  have h₂ := mul_le_mul_of_nonneg_left hy (show 0 ≤ 3 * a * (1 - a) ^ 2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hz (show 0 ≤ (1 - a) ^ 3 by positivity)
  linarith only [h₂, h₃]

/-- The conditional density beyond the maximal plateau cannot be uniform. -/
theorem plateau_tailEntropy_pos (hhalf : f 0 = 1 / 2) (hnu : law f ≠ uniformLaw 1) :
    0 < tailEntropy f (plateauRadius f) := by
  obtain ⟨ha, _, hfa, hs, hlt⟩ := h.plateauRadius_spec hhalf hnu
  obtain ⟨hinit, hzero, _⟩ := tailEntropy_of_cdf h.measurable h.nonneg
    h.integrable.integrableOn (h.pos_of_tail ha hs) hs (h.tailSlope_nonneg ha hs) (h.tail_cdf ha hs)
  refine hinit.1.lt_of_ne fun he => hs.ne' ?_
  apply (integral_eq_zero_iff_of_nonneg h.nonneg h.integrable.integrableOn).mpr
  filter_upwards [hzero.mp he.symm, ae_restrict_mem measurableSet_Ioi] with y hy hy'
  exact le_antisymm (le_of_not_gt fun hp => (hlt y hy').ne ((hy hp).trans hfa)) (h.nonneg y)

/-- Application at the *largest* plateau, with the tail parameters used in
the capacity comparison. This states the consequences of (20)–(22) together. -/
theorem plateau_flat (hhalf : f 0 = 1 / 2) (hnu : law f ≠ uniformLaw 1) :
    let a := plateauRadius f
    let t := 1 - a
    let r := tailEntropy f a
    0 < t ∧ t ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧
    (law f).real {z | a < |z|} = t ∧ entropy f = log 2 + t * r ∧
    v ^ 2 ≤ (1 + 3 * t ^ 2 + 2 * t ^ 3) ^ r := by
  obtain ⟨ha, ha', hfa, hs, _⟩ := h.plateauRadius_spec hhalf hnu
  have hr := h.plateau_tailEntropy_pos hhalf hnu
  have hr' := (h.tail_initial ha hs).2.1
  obtain ⟨h₁, h₂⟩ := h.flat hhalf ha ha' hfa
  exact ⟨sub_pos.mpr ha', sub_le_self _ ha, hr, hr',
    h.plateau_probability hhalf ha hfa, h.plateau_entropy hhalf ha hfa hs, h₁.trans h₂⟩

end IsNoise

end UnifBest
