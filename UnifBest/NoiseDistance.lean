module

public import UnifBest.Moments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The squared distance in the localization argument

At fixed variance the moment bounds give a common bound for the densities.
The squared distance to a reference density is Lipschitz in the integral
of the absolute difference. Its exact interpolation formula gives the
strict convexity needed for the perturbation in Lemma 4.
-/

public section

open MeasureTheory Real Filter
open scoped Topology

namespace UnifBest

/-- The squared `L²` distance between the noise density and a reference density. -/
@[expose] noncomputable def noiseDistance (f g : ℝ → ℝ) : ℝ :=
  ∫ x, (f x - g x) ^ 2

variable {u v a s : ℝ} {f g w : ℝ → ℝ}

theorem noiseDistance_nonneg (f g : ℝ → ℝ) : 0 ≤ noiseDistance f g :=
  integral_nonneg fun _ => sq_nonneg _

@[simp] theorem noiseDistance_self (f : ℝ → ℝ) : noiseDistance f f = 0 := by
  simp [noiseDistance]

theorem noiseDistance_comm (f g : ℝ → ℝ) : noiseDistance f g = noiseDistance g f := by
  simp only [noiseDistance, show ∀ x, (f x - g x) ^ 2 = (g x - f x) ^ 2 by intro x; ring]

theorem noiseDistance_congr {w' : ℝ → ℝ}
    (hfg : f =ᵐ[volume] g) (hw : w =ᵐ[volume] w') : noiseDistance f w = noiseDistance g w' := by
  apply integral_congr_ae
  filter_upwards [hfg, hw] with x hx hy
  rw [hx, hy]

namespace IsNoise

variable (hf : IsNoise v f) (hg : IsNoise u g) (hw : IsNoise a w)

include hf in
/-- The common peak bound for densities of variance `v² / 3`. -/
theorem density_bound (hv : 0 < v) (x : ℝ) : f x ≤ √6 / (2 * v) := by
  have hm := (hf.moment_interpolation (Or.inr rfl)).1
  rw [hf.absMoment_two, interpolatedMoment_eq hf.scale_pos] at hm
  norm_num [Nat.factorial] at hm
  have he : exp ((entropy f - minEntropy f) * log 6) ≤ 6 := by
    exact (exp_le_exp.mpr (mul_le_of_le_one_left (log_nonneg (by norm_num : (1 : ℝ) ≤ 6))
      hf.entropy_gap.2)).trans_eq (exp_log (by norm_num))
  have hs : v ≤ √6 * scale f := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) hf.scale_pos.le)
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    linarith only [hm, mul_le_mul_of_nonneg_left he (sq_nonneg (scale f))]
  apply (hf.le_zero x).trans
  rw [hf.scale_eq] at hs
  have h₀ := hf.pos_zero
  field_simp at hs ⊢
  linarith only [hs]

include hf hg in
theorem integrable_noiseDistance : Integrable (fun x => (f x - g x) ^ 2) := by
  simp_rw [sq]
  refine (hf.integrable.sub hg.integrable).mul_bdd
    (hf.measurable.sub hg.measurable).aestronglyMeasurable (c := f 0 + g 0) ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    constructor <;> linarith only [hf.nonneg x, hg.nonneg x, hf.le_zero x, hg.le_zero x]

include hf hg in
/-- Bounding the two squares separately bounds the perturbation uniformly
on any class with bounded peaks. -/
theorem noiseDistance_le : noiseDistance f g ≤ f 0 + g 0 := by
  have hi := hf.integrable.const_mul (f 0)
  have hj := hg.integrable.const_mul (g 0)
  calc
    _ ≤ ∫ x, f 0 * f x + g 0 * g x := by
      refine integral_mono (hf.integrable_noiseDistance hg) (hi.fun_add hj) fun x => ?_
      dsimp
      linarith only [mul_le_mul_of_nonneg_right (hf.le_zero x) (hf.nonneg x),
        mul_le_mul_of_nonneg_right (hg.le_zero x) (hg.nonneg x), mul_nonneg (hf.nonneg x) (hg.nonneg x)]
    _ = _ := by
      rw [integral_add hi hj, integral_const_mul, integral_const_mul, hf.integral, hg.integral]
      ring

include hf in
theorem noiseDistance_le_of_variance (hw : IsNoise v w) (hv : 0 < v) :
    noiseDistance f w ≤ √6 / v := by
  exact (hf.noiseDistance_le hw).trans
    ((add_le_add (hf.density_bound hv 0) (hw.density_bound hv 0)).trans_eq (by ring))

include hf hg in
theorem noiseDistance_eq_zero_iff : noiseDistance f g = 0 ↔ law f = law g := by
  rw [noiseDistance, integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    (hf.integrable_noiseDistance hg)]
  constructor
  · intro he
    apply withDensity_congr_ae
    filter_upwards [he] with x hx
    have he' : f x = g x := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    rw [he']
  · intro he
    filter_upwards [hf.ae_eq_of_law_eq hg.measurable hg.nonneg he] with x hx
    simp [hx]

include hf hg in
theorem noiseDistance_pos (hne : law f ≠ law g) : 0 < noiseDistance f g :=
  (noiseDistance_nonneg f g).lt_of_ne (fun he => hne ((hf.noiseDistance_eq_zero_iff hg).mp he.symm))

include hf hg hw in
/-- The deficit is independent of the reference density. -/
theorem noiseDistance_mix (s : ℝ) :
    noiseDistance (fun x => s * f x + (1 - s) * g x) w =
      s * noiseDistance f w + (1 - s) * noiseDistance g w - s * (1 - s) * noiseDistance f g := by
  have h₁ := (hf.integrable_noiseDistance hw).const_mul s
  have h₂ := (hg.integrable_noiseDistance hw).const_mul (1 - s)
  have h₃ := (hf.integrable_noiseDistance hg).const_mul (s * (1 - s))
  have he (x : ℝ) : (s * f x + (1 - s) * g x - w x) ^ 2 =
      s * (f x - w x) ^ 2 + (1 - s) * (g x - w x) ^ 2 - s * (1 - s) * (f x - g x) ^ 2 := by
    ring
  simp only [noiseDistance, he]
  rw [integral_sub (h₁.fun_add h₂) h₃, integral_add h₁ h₂]
  simp only [integral_const_mul]

include hf hg hw in
theorem noiseDistance_strict (hne : law f ≠ law g) (hs : 0 < s) (hs' : s < 1) :
    noiseDistance (fun x => s * f x + (1 - s) * g x) w <
      s * noiseDistance f w + (1 - s) * noiseDistance g w := by
  rw [hf.noiseDistance_mix hg hw]
  exact sub_lt_self _ (mul_pos (mul_pos hs (sub_pos.mpr hs')) (hf.noiseDistance_pos hg hne))

include hf hg hw in
/-- Quantitative continuity for arbitrary bounded peaks. -/
theorem noiseDistance_sub_le {C : ℝ} (hf₀ : f 0 ≤ C) (hg₀ : g 0 ≤ C) (hw₀ : w 0 ≤ C) :
    |noiseDistance f w - noiseDistance g w| ≤ 2 * C * ∫ x, |f x - g x| := by
  rw [noiseDistance, noiseDistance, ← integral_sub (hf.integrable_noiseDistance hw)
    (hg.integrable_noiseDistance hw), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _)
    ((hf.integrable.sub hg.integrable).abs.const_mul (2 * C)) ?_)
  filter_upwards with x
  have he : |f x + g x - 2 * w x| ≤ 2 * C := by
    rw [abs_sub_le_iff]
    constructor <;> linarith only [hf.nonneg x, hg.nonneg x, hw.nonneg x,
      (hf.le_zero x).trans hf₀, (hg.le_zero x).trans hg₀, (hw.le_zero x).trans hw₀]
  rw [show (f x - w x) ^ 2 - (g x - w x) ^ 2 = (f x + g x - 2 * w x) * (f x - g x)
    by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

variable {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ}

include hf hw in
/-- On a family of fixed positive variance the Lipschitz constant above
does not depend on the varying density. -/
theorem tendsto_noiseDistance (hv : 0 < v) (hF : ∀ᶠ i in L, IsNoise v (F i))
    (ht : Tendsto (fun i => ∫ x, |F i x - f x|) L (𝓝 0)) :
    Tendsto (fun i => noiseDistance (F i) w) L (𝓝 (noiseDistance f w)) := by
  let C := max (√6 / (2 * v)) (w 0)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
    (g := fun i => 2 * C * ∫ x, |F i x - f x|)
  · filter_upwards [hF] with i hi
    rw [Real.dist_eq]
    exact hi.noiseDistance_sub_le hf hw ((hi.density_bound hv 0).trans (le_max_left _ _))
      ((hf.density_bound hv 0).trans (le_max_left _ _)) (le_max_right _ _)
  · simpa using ht.const_mul (2 * C)

include hf in
/-- Scheffé's argument for probability densities. The integrable limit
density dominates each pointwise minimum. -/
theorem tendsto_integral_abs_sub [L.IsCountablyGenerated] (hF : ∀ᶠ i in L, IsNoise u (F i))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => F i x) L (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, |F i x - f x|) L (𝓝 0) := by
  have hm : Tendsto (fun i => ∫ x, min (F i x) (f x)) L (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hf.integrable ?_
    · exact hF.mono fun i hi => (hi.measurable.min hf.measurable).aestronglyMeasurable
    · filter_upwards [hF] with i hi
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (le_min (hi.nonneg x) (hf.nonneg x))]
        exact min_le_right _ _
    · filter_upwards [ht] with x hx
      simpa using hx.min (tendsto_const_nhds (x := f x))
  rw [hf.integral] at hm
  have hh := (tendsto_const_nhds (x := (2 : ℝ))).sub (hm.const_mul 2)
  rw [mul_one, sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [hF] with i hi
  have he (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
      ring
  simp_rw [he]
  have hmin : Integrable (fun x => min (F i x) (f x)) := hi.integrable.inf hf.integrable
  rw [integral_sub (hi.integrable.fun_add hf.integrable) (hmin.const_mul 2),
    integral_add hi.integrable hf.integrable, integral_const_mul, hi.integral, hf.integral]
  ring

include hf hw in
theorem tendsto_noiseDistance_of_ae [L.IsCountablyGenerated] (hv : 0 < v)
    (hF : ∀ᶠ i in L, IsNoise v (F i))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => F i x) L (𝓝 (f x))) :
    Tendsto (fun i => noiseDistance (F i) w) L (𝓝 (noiseDistance f w)) :=
  hf.tendsto_noiseDistance hw hv hF (hf.tendsto_integral_abs_sub hF ht)

end IsNoise

end UnifBest
