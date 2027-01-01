module

public import UnifBest.Curvature
public import UnifBest.RemainderKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating the periodized remainder in Lemma 9

Periodicity lets us factor the curvature out of the signed weight sum.
Nonnegativity then permits the uniform weight bound, and integrating over
one period contributes exactly `4 * l`.

For the application to level radii, `IntegratedRemainder.lean` supplies
absolute integrability separately to justify the use of Fubini's theorem.
-/

public section

open MeasureTheory Real Set

namespace UnifBest

variable {l t V : ℝ} {W : ℝ → ℝ}

/-- A pointwise upper bound on a periodized weight suffices for the whole
remainder. The integral is real-valued and is zero by convention if its
integrand is not integrable. -/
theorem curvature_weight_le {g : ℝ → ℝ} {K : ℝ} (hl : 0 < l) (hK : 0 ≤ K)
    (hb : ∀ z : ℝ, |z| ≤ 1 → (∑' j : ℤ, g (z + 2 * (j : ℝ))) ≤ K) (x : ℝ) :
    (∫ z : ℝ, curvature l (x + z) * g z) ≤ 4 * l * K := by
  let F (z : ℝ) := curvature l (x + z) * g z
  have hn : 0 ≤ 4 * l * K := by positivity
  by_cases hi : Integrable F
  · rw [integral_periodization hi (one_pos : (0 : ℝ) < 1)]
    let G (z : ℝ) := ∑' j : ℤ, F (z + j • ((2 : ℝ) * 1))
    by_cases hi' : IntegrableOn G (Ioc (-1) 1)
    · have hc : Continuous (fun z => curvature l (x + z) * K) :=
        ((curvature_continuous hl).comp (continuous_const.add continuous_id)).mul continuous_const
      have he : (∫ z in Ioc (-1 : ℝ) 1, curvature l (x + z) * K) = 4 * l * K := by
        rw [integral_mul_const, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          curvature_integral hl]
      apply le_trans _ he.le
      apply setIntegral_mono_on hi' hc.integrableOn_Ioc measurableSet_Ioc
      intro z hz
      have he' (j : ℤ) : F (z + j • ((2 : ℝ) * 1)) =
          curvature l (x + z) * g (z + 2 * (j : ℝ)) := by
        unfold F
        rw [mul_one, ← add_assoc, (curvature_periodic hl).zsmul j,
          zsmul_eq_mul, mul_comm (j : ℝ)]
      unfold G
      simp only [he', tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hb _ (abs_le.mpr ⟨hz.1.le, hz.2⟩))
        (curvature_nonneg hl _)
    · rw [integral_undef hi']
      exact hn
  · rw [integral_undef hi]
    exact hn

/-- The integrated estimate of Lemma 9 after the signed tail estimates. -/
theorem remainder_bound (hl : 0 < l) (ht : 0 < t) (ht' : t ≤ 1 / 2) (hV : 0 ≤ V)
    (hW : ∀ y, 0 ≤ y → W y ≤ 3 / 4 * V * exp (-y) - 1 / 4 * V * max (1 - y) 0 ^ 3)
    (hn : ∀ y, 1 ≤ y → 0 ≤ W y) (x : ℝ) :
    l * (t ^ 2 * V) + t ^ 2 / 4 * (∫ z : ℝ, curvature l (x + 1 + z) * W (|z| / t)) ≤
      3 * l * (t ^ 2 * V) / (2 * (1 - exp (-2 / t))) := by
  let C := (1 + exp (-2 / t)) / (1 - exp (-2 / t)) - 1 / 3
  have hC : 0 ≤ C := by
    have hd : 0 < 1 - exp (-2 / t) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ht))
    exact sub_nonneg.mpr ((le_div_iff₀ hd).mpr (by linarith only [exp_pos (-2 / t)]))
  have hb := curvature_weight_le (g := fun z => W (|z| / t)) hl
    (show 0 ≤ 3 / 4 * V * C by positivity)
    (fun _ hz => (remainder_weight_sum_le ht ht' hz hW hn hV).2) (x + 1)
  calc
    _ ≤ l * (t ^ 2 * V) + t ^ 2 / 4 * (4 * l * (3 / 4 * V * C)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hb (by positivity)) _
    _ = (1 + 3 / 4 * C) * (l * (t ^ 2 * V)) := by ring
    _ = _ := by
      unfold C
      rw [remainder_kernel_coefficient ht]
      ring

end UnifBest
