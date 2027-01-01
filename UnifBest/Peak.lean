module

public import UnifBest.IntegratedRemainder
public import UnifBest.PeakTest
public import UnifBest.RemainderBound
public import UnifBest.OneSided
public import UnifBest.Low
public import UnifBest.Support

/-!
# Matching the peak and completing the comparison on the reduced family

The cancellation in (49) uses the signed difference of the two second
moments. Splitting it after the exchange of integrals keeps the same
factor of one quarter for both tails.
-/

public section
open MeasureTheory Real Set

namespace UnifBest

variable {f : ℝ → ℝ} {v l t p : ℝ}

private theorem int_shifted_sq {μ : Measure ℝ} {D : ℝ → ℝ} (hm : Measurable D)
    (hi : Integrable (fun r => D r ^ 2) μ) (z : ℝ) :
    Integrable (fun r => max (D r - |z|) 0 ^ 2) μ := by
  refine hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (D r)]
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le ((sub_le_self _ (abs_nonneg z)).trans (le_abs_self _)) (abs_nonneg _)) _

theorem IsNoise.averagedSquare_eq (h : IsNoise v f) (ht : 0 < t) (ht' : t ≤ 1)
    (hhalf : f 0 = 1 / 2) (hfa : f (1 - t) = f 0) (z : ℝ) :
    averagedSquare f z = t ^ 2 * (upperSquare f t (|z| / t) - lowerSquare f t (|z| / t)) := by
  have hm := h.measurable_radius.sub_const 1
  have hi := h.integrable_radius_centered_sq hhalf
  have hi' : IntegrableOn (fun r => (-(radius f r - 1))^2) (Ioo (0:ℝ) 1) := by
    simpa only [neg_sq] using hi
  simp only [averagedSquare, signedSquare, upperSquare, lowerSquare]
  rw [integral_sub (int_shifted_sq hm hi z) (int_shifted_sq (D := fun r => -(radius f r - 1)) hm.neg hi' z), mul_sub,
    ← integral_const_mul, ← integral_const_mul]
  congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioo <;> intro r hr <;> dsimp only <;>
    rw [h.radius_eq_excessLength hhalf (sub_nonneg.mpr ht') (sub_lt_self 1 ht) hfa hr,
      sub_sub_cancel, ← mul_pow, mul_max_of_nonneg _ _ ht.le, mul_zero] <;>
    congr 2 <;> field_simp <;> ring


private theorem nonneg_diff (f : ℝ → ℝ) (t y : ℝ) (hy : 1 ≤ y) :
    0 ≤ upperSquare f t y - lowerSquare f t y := by
  have hz (r : ℝ) : max (1 - excessLength f (1 - t) r - y) 0 = 0 := by
    have hn : 0 ≤ excessLength f (1 - t) r := measureReal_nonneg
    exact max_eq_right (by linarith)
  simp only [upperSquare, lowerSquare, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, integral_zero, sub_zero]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Lemma 9, equation (47). The variance here is that of the *radius*,
identified with the rescaled variance of the excess length. -/
theorem IsNoise.peak (h : IsNoise v f) (hv : 0 < v) (hl : 0 < l) (ht : 0 < t)
    (ht' : t ≤ 1 / 2) (hhalf : f 0 = 1 / 2) (hf : ExponentialTail f t p) :
    penalizedCapacity l (law f) ≤ uniformJ l - t * tailEntropy f (1 - t) +
      3 * l * (t ^ 2 * excessVariance f t) / (2 * (1 - exp (-2 / t))) := by
  have ht₁ : t ≤ 1 := by linarith
  have hfa := hf.plateau ht hhalf
  obtain ⟨_, _, _, hs, _, _, he, _⟩ := h.exponential_parameters hv ht ht₁ hhalf hf
  refine h.penalized_le_of_window hhalf hl he fun x => ?_
  let W := fun y => upperSquare f t y - lowerSquare f t y
  have hb := remainder_bound (W := W) hl ht ht' hs (fun y hy => by
    obtain ⟨h₁, h₂⟩ := h.one_sided_bounds ht ht₁ hhalf hf hy
    exact sub_le_sub h₁ h₂) (nonneg_diff f t) x
  rw [h.window_remainder hhalf hl, h.variance_radius hhalf ht ht₁ hfa]
  have hk (z : ℝ) : curvature l (x + 1 + z) * averagedSquare f z =
      t ^ 2 * (curvature l (x + 1 + z) * W (|z| / t)) := by
    rw [h.averagedSquare_eq ht ht₁ hhalf hfa, mul_left_comm]
  simp_rw [hk]
  rw [integral_const_mul]
  linarith only [hb]

/-- Proposition 10, including the common boundary with Proposition 8. -/
theorem IsNoise.low_multiplier (h : IsNoise v f) (hv : 0 < v) (hl : 0 < l)
    (ht : 0 < t) (ht' : t ≤ 1) (hhalf : f 0 = 1 / 2) (hf : ExponentialTail f t p)
    (hlow : 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹) ≤ p / t) :
    penalizedCapacity l (law f) < uniformJ (l * v ^ 2) := by
  rcases le_total t (1/2) with hsmall | hlarge
  · exact h.low_of_peak hv hl ht hsmall hhalf hf hlow (h.peak hv hl ht hsmall hhalf hf)
  · exact h.low_large_tail hv hl hlarge ht' hhalf hf hlow

/-- The hypothesis of Lemma 4. Here `t` is the mass off the plateau.
The unbounded exponential tail is included at `p = 1`. -/
@[expose] def ReducedComparison : Prop :=
  ∀ l v : ℝ, 0 < l → 0 < v → ∀ f : ℝ → ℝ, IsNoise v f → f 0 = 1 / 2 →
    ∀ t p : ℝ, 0 < t → t ≤ 1 → ExponentialTail f t p →
      penalizedCapacity l (law f) < uniformJ (l * v ^ 2)

/-- Equation (33) for the entire normalized reduced family. -/
theorem reduced_comparison : ReducedComparison := by
  intro l v hl hv f h hhalf t p ht ht' hf
  rcases le_total (p / t) (2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹)) with hhigh | hlow
  · exact h.high_multiplier hv hl ht ht' hhalf hf hhigh
  · exact h.low_multiplier hv hl ht ht' hhalf hf hlow

end UnifBest
