module

public import UnifBest.Regularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A perturbation preserving the prescribed moments

Subtracting the mean of each direction enforces the mass constraint.
The second-moment constraint then has two coefficients and one equation.
A common rescaling enforces both coefficient bounds and the bound on
the perturbation throughout the support.
-/

public section

open MeasureTheory Set

namespace UnifBest

namespace IsNoise

variable {v D : ℝ} {f P Q : ℝ → ℝ}

private theorem two_coefficients (u w : ℝ) :
    ∃ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) ∧ r * u + s * w = 0 := by
  by_cases hu : u = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hu]⟩
  · exact ⟨-w, u, Or.inr hu, by ring⟩

private theorem continuous_integrable_on_support (h : IsNoise v f)
    (hD : ∀ x, D < |x| → f x = 0) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (law f) := by
  let := h.probability
  have hs : ∀ᵐ x ∂law f, x ∈ Icc (-D) D := by
    rw [law, ae_withDensity_iff h.measurable.ennreal_ofReal]
    refine ae_of_all _ fun x hx => abs_le.mp (le_of_not_gt fun hlt => hx ?_)
    simp [hD x hlt]
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact hg.integrableOn_Icc

private theorem centered_direction (h : IsNoise v f) (hD : ∀ x, D < |x| → f x = 0)
    (hP : Continuous P) (hQ : Continuous Q) :
    ∃ a r s : ℝ, (r ≠ 0 ∨ s ≠ 0) ∧
      (∫ x, a + r * P x + s * Q x ∂law f) = 0 ∧
      (∫ x, (a + r * P x + s * Q x) * x ^ 2 ∂law f) = 0 := by
  let := h.probability
  let m (g : ℝ → ℝ) := ∫ x, g x ∂law f
  let C (g : ℝ → ℝ) (x : ℝ) := g x - m g
  have hc {g : ℝ → ℝ} (hg : Continuous g) : Continuous (C g) := hg.sub continuous_const
  have hzero {g : ℝ → ℝ} (hg : Continuous g) : (∫ x, C g x ∂law f) = 0 := by
    unfold C m
    rw [integral_sub (h.continuous_integrable_on_support hD hg) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  let U (g : ℝ → ℝ) (x : ℝ) := C g x * x ^ 2
  have hi {g : ℝ → ℝ} (hg : Continuous g) : Integrable (U g) (law f) :=
    h.continuous_integrable_on_support hD ((hc hg).mul (by fun_prop))
  obtain ⟨r, s, hrs, he⟩ := two_coefficients (m (U P)) (m (U Q))
  let a := -(r * m P + s * m Q)
  have ha (x : ℝ) : a + r * P x + s * Q x = r * C P x + s * C Q x := by
    unfold a C
    ring
  refine ⟨a, r, s, hrs, ?_, ?_⟩
  · simp_rw [ha]
    rw [integral_add ((h.continuous_integrable_on_support hD (hc hP)).const_mul r)
      ((h.continuous_integrable_on_support hD (hc hQ)).const_mul s),
      integral_const_mul, integral_const_mul, hzero hP, hzero hQ]
    ring
  · have hu (x : ℝ) : (a + r * P x + s * Q x) * x ^ 2 = r * U P x + s * U Q x := by
      rw [ha]
      unfold U
      ring
    simp_rw [hu]
    rw [integral_add ((hi hP).const_mul r) ((hi hQ).const_mul s),
      integral_const_mul, integral_const_mul]
    exact he

/-- Choose a nontrivial coefficient pair for the two directions. Their
combination with a constant preserves the mass and second moment. -/
theorem choose_direction (h : IsNoise v f) (hD : ∀ x, D < |x| → f x = 0)
    {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    ∃ a r s : ℝ, (r ≠ 0 ∨ s ≠ 0) ∧ |r| ≤ 1 / 4 ∧ |s| ≤ 1 / 4 ∧
      (∀ x, 0 < f x → |a + r * P x + s * Q x| ≤ 1 / 2) ∧
      (∫ x, f x * (a + r * P x + s * Q x)) = 0 ∧
      (∫ x, f x * ((a + r * P x + s * Q x) * x ^ 2)) = 0 := by
  obtain ⟨a, r, s, hrs, h₀, h₂⟩ := h.centered_direction hD hP hQ
  have hc : Continuous (fun x => a + r * P x + s * Q x) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -D) (b := D)).exists_bound_of_continuousOn
    hc.continuousOn
  let M := 1 + |C| + |r| + |s|
  let k := 1 / (4 * M)
  have hM : 0 < M := by unfold M; positivity
  have hk : 0 < k := by unfold k; positivity
  have hb (y : ℝ) (hy : |y| ≤ M) : |k * y| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hk]
    apply (mul_le_mul_of_nonneg_left hy hk.le).trans_eq
    unfold k
    field_simp
  have he (x : ℝ) :
      k * a + k * r * P x + k * s * Q x = k * (a + r * P x + s * Q x) := by ring
  refine ⟨k * a, k * r, k * s, hrs.imp (mul_ne_zero hk.ne') (mul_ne_zero hk.ne'),
    hb _ ?_, hb _ ?_, ?_, ?_, ?_⟩
  · unfold M
    linarith only [abs_nonneg C, abs_nonneg s]
  · unfold M
    linarith only [abs_nonneg C, abs_nonneg r]
  · intro x hx
    have hle : |x| ≤ D := le_of_not_gt fun ht => hx.ne' (hD x ht)
    have hu := hC x (abs_le.mp hle)
    rw [Real.norm_eq_abs] at hu
    rw [he]
    apply le_trans (hb _ (hu.trans ?_)) (by norm_num)
    unfold M
    linarith only [le_abs_self C, abs_nonneg r, abs_nonneg s]
  · rw [h.integral_mul]
    simp_rw [he]
    rw [integral_const_mul, h₀, mul_zero]
  · rw [h.integral_mul]
    simp_rw [he, mul_assoc k _ (_ ^ 2)]
    rw [integral_const_mul, h₂, mul_zero]

end IsNoise

end UnifBest
