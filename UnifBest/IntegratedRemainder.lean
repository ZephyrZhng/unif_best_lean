module

public import UnifBest.TailParameters
public import UnifBest.Curvature
public import UnifBest.WindowTaylor
public import UnifBest.RadiusVariance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini for the remainder in (49)

At each level, the signed quadratic kernel vanishes outside the
interval of radius `|R - 1|`. Its absolute integral is at most
`2 * (R + 1)^3`. The third moment of the random radius is finite.
-/

@[expose] public section
open MeasureTheory Set Real

namespace UnifBest

noncomputable def signedSquare (d z : ℝ) : ℝ :=
  max (d - |z|) 0 ^ 2 - max (-d - |z|) 0 ^ 2

private theorem signedSquare_bound {R : ℝ} (hR : 0 ≤ R) (z : ℝ) :
    ‖signedSquare (R - 1) z‖ ≤
      (Icc (-(R+1)) (R+1)).indicator (fun _ => (R+1)^2) z := by
  rw [Real.norm_eq_abs, signedSquare]
  by_cases hz : z ∈ Icc (-(R+1)) (R+1)
  · rw [indicator_of_mem hz, abs_le]
    have ha (d : ℝ) (hd : d ≤ R+1) : max (d - |z|) 0 ^ 2 ≤ (R+1)^2 :=
      pow_le_pow_left₀ (le_max_right _ _)
        (max_le ((sub_le_self _ (abs_nonneg z)).trans hd) (by positivity)) 2
    constructor
    · linarith only [sq_nonneg (max (R-1-|z|) 0), ha (-(R-1)) (by linarith)]
    · linarith only [ha (R-1) (by linarith), sq_nonneg (max (-(R-1)-|z|) 0)]
  · have hz' : R+1 < |z| := lt_of_not_ge (fun hu => hz (abs_le.mp hu))
    rw [indicator_of_notMem hz, max_eq_right (by linarith), max_eq_right (by linarith)]
    simp

variable {f : ℝ → ℝ} {v l : ℝ}

private theorem envelope_integrable {μ : Measure ℝ} {R : ℝ → ℝ}
    (hR : Measurable R) (h₀ : ∀ r, 0 ≤ R r)
    (hi : Integrable (fun r => (R r + 1)^3) μ) :
    Integrable (fun p : ℝ × ℝ => signedSquare (R p.1 - 1) p.2) (μ.prod volume) := by
  let D := fun p : ℝ × ℝ => R p.1 + 1
  let S := {p : ℝ × ℝ | p.2 ∈ Icc (-D p) (D p)}
  have hm : Measurable D := (hR.comp measurable_fst).add_const _
  have hS : MeasurableSet S :=
    (measurableSet_le hm.neg measurable_snd).inter (measurableSet_le measurable_snd hm)
  have hE : Integrable (S.indicator (fun p => D p ^ 2)) (μ.prod volume) := by
    refine (integrable_prod_iff ((hm.pow_const 2).indicator hS).aestronglyMeasurable).mpr ?_
    have hsec (r : ℝ) : (fun z => S.indicator (fun p => D p ^ 2) (r, z)) =
        (Icc (-(R r+1)) (R r+1)).indicator (fun _ => (R r+1)^2) := by
      ext z
      simp only [indicator, S, D, mem_ofPred]
    simp_rw [hsec]
    refine ⟨ae_of_all _ fun r => (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp)), ?_⟩
    refine (hi.const_mul 2).congr (ae_of_all _ fun r => ?_)
    simp_rw [fun z => congrFun (hsec r) z, norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Icc,
      setIntegral_const, Real.volume_real_Icc_of_le (neg_le_self (by linarith [h₀ r])),
      smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    ring
  refine hE.mono' (by unfold signedSquare; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards with p
  simpa only [S, D, indicator, mem_ofPred] using signedSquare_bound (h₀ p.1) p.2

theorem integrable_remainder (h : IsNoise v f) (hl : 0 < l)
    (hi : IntegrableOn (fun r => (radius f r + 1)^3) (Ioo (0:ℝ) 1)) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => curvature l (x + 1 + p.2) *
      signedSquare (radius f p.1 - 1) p.2) ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
  obtain ⟨C, hC⟩ := ((curvature_periodic hl).isBounded_of_continuous (by norm_num)
    (curvature_continuous hl)).exists_norm_le
  have hm := curvature_continuous hl
  exact (envelope_integrable h.measurable_radius (radius_nonneg f) hi).bdd_mul (by fun_prop)
    (ae_of_all _ fun p => hC _ (mem_range_self _))

/-- Signed second moments averaged over levels of the density. -/
noncomputable def averagedSquare (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ r in Ioo (0:ℝ) 1, signedSquare (radius f r - 1) z

/-- Average the two-sided Taylor expansion. The linear term drops out
because the level radius has mean one. -/
theorem IsNoise.window_remainder (h : IsNoise v f) (hhalf : f 0 = 1 / 2)
    (hl : 0 < l) (x : ℝ) :
    (∫ r in Ioo (0:ℝ) 1, window l x (radius f r)) =
      window l x 1 + l * (∫ r in Ioo (0:ℝ) 1, (radius f r - 1)^2) +
        1/4 * ∫ z : ℝ, curvature l (x + 1 + z) * averagedSquare f z := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have : IsProbabilityMeasure μ := level_probability
  let W := fun r z : ℝ => curvature l (x + 1 + z) * signedSquare (radius f r - 1) z
  have hw : Integrable (Function.uncurry W) (μ.prod volume) :=
    integrable_remainder h hl (h.integrable_radius_one_add_cube hhalf) x
  obtain ⟨m, hm⟩ := window_taylor hl x
  have hE (r : ℝ) : window l x (radius f r) =
      window l x 1 + m * (radius f r - 1) + l * (radius f r - 1)^2 +
        1/4 * ∫ z, W r z := by
    simpa only [W, signedSquare, show 1 + (radius f r - 1) = radius f r by ring]
      using hm (radius f r - 1)
  have hR : Integrable (radius f) μ := by
    simpa only [pow_one, IntegrableOn, μ] using h.integrable_radius_pow hhalf (show 1 ≤ 3 by decide)
  have h₁ : Integrable (fun r => radius f r - 1) μ := hR.sub (integrable_const _)
  have h₂ : Integrable (fun r => (radius f r - 1)^2) μ :=
    h.integrable_radius_centered_sq hhalf
  have h₃ := (integrable_const (μ := μ) (window l x 1)).fun_add (h₁.const_mul m)
  have h₄ := h₃.fun_add (h₂.const_mul l)
  have h₅ : Integrable (fun r => ∫ z, W r z) μ := hw.integral_prod_left
  have hlin : (∫ r, (radius f r - 1) ∂μ) = 0 := by
    rw [integral_sub hR (integrable_const _), integral_const, probReal_univ, one_smul,
      h.radius_integral hhalf, sub_self]
  simp_rw [hE]
  rw [integral_add h₄ (h₅.const_mul _), integral_add h₃ (h₂.const_mul _),
    integral_add (integrable_const _) (h₁.const_mul _), integral_const_mul, hlin,
    integral_const_mul, integral_const_mul, integral_integral_swap hw]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero, W,
    integral_const_mul, averagedSquare, μ]

end UnifBest
