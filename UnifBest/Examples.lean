module
public import UnifBest.Basic
public import UnifBest.Interpolation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Equality for the two reference laws

Compute every absolute moment using the even representatives and the Gamma
integral. The entropy of a noise representative is determined by its law.
In particular the values at the two endpoints of a uniform interval play
no role.
-/

public section

open Real MeasureTheory Set
namespace UnifBest
variable {v m : ℝ} {f : ℝ → ℝ}

private theorem integral_symmLaw_abs_pow {g : ℝ → ℝ} (hg : Measurable g)
    (hnn : ∀ z, 0 ≤ g z) (k : ℕ) :
    (∫ z : ℝ, |z| ^ k ∂law (fun z => g |z|)) = 2 * ∫ z in Ioi (0 : ℝ), g z * z ^ k := by
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun z : ℝ => g |z|) by fun_prop).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]
  exact integral_comp_abs (f := fun x => g x * x ^ k)

/-- All absolute moments of the uniform law, including normalization at zero. -/
theorem integral_uniformLaw_abs_pow (hm : 0 < m) (k : ℕ) :
    (∫ z : ℝ, |z| ^ k ∂uniformLaw m) = m ^ k / ((k : ℝ) + 1) := by
  let g := fun z : ℝ => if z ≤ m then 1 / (2 * m) else 0
  have hg : Measurable g := Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const measurable_const
  have hnn : ∀ z, 0 ≤ g z := by intro z; unfold g; split <;> positivity
  rw [uniformLaw_eq_symmetric, integral_symmLaw_abs_pow hg hnn]
  have hfun : (fun z : ℝ => g z * z ^ k) =
      (Iic m).indicator (fun t : ℝ => (1 / (2 * m)) * t ^ k) := by
    funext z
    simp [g, indicator, ite_mul]
  rw [hfun, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_const_mul,
    ← intervalIntegral.integral_of_le hm.le, integral_pow]
  rw [zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ]
  field_simp

/-- The centered Laplace law has the absolute moments of an exponential law. -/
theorem integral_laplaceLaw_abs_pow (hm : 0 < m) (k : ℕ) :
    (∫ z : ℝ, |z| ^ k ∂laplaceLaw m) = (k.factorial : ℝ) * m ^ k := by
  let g : ℝ → ℝ := fun z => exp (-z / m) / (2 * m)
  have hg : Measurable g := by unfold g; fun_prop
  have hnn : ∀ z, 0 ≤ g z := by intro z; unfold g; positivity
  rw [laplaceLaw, integral_symmLaw_abs_pow hg hnn]
  have hfun : (fun z : ℝ => g z * z ^ k) =
      fun z => (z ^ k * exp (-(m⁻¹ * z))) / (2 * m) := by
    funext z
    unfold g
    rw [neg_div, ← div_eq_inv_mul]
    ring
  have hint := integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (k : ℝ) + 1 by positivity) (inv_pos.mpr hm)
  rw [one_div, inv_inv, Gamma_nat_eq_factorial, ← Nat.cast_succ, rpow_natCast] at hint
  simp only [Nat.cast_succ, add_sub_cancel_right, rpow_natCast] at hint
  rw [hfun, integral_div, hint, pow_succ]
  field_simp

/-- Equality of laws identifies measurable nonnegative density representatives
up to a null set. This allows changing the values at the uniform endpoints. -/
theorem IsNoise.ae_eq_of_law_eq (hf : IsNoise v f) {g : ℝ → ℝ}
    (hg : Measurable g) (hgn : ∀ z, 0 ≤ g z) (heq : law f = law g) : f =ᵐ[volume] g := by
  have h := (withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
    hg.ennreal_ofReal.aemeasurable).mp heq
  exact h.mono fun z hz => (ENNReal.ofReal_eq_ofReal_iff (hf.nonneg z) (hgn z)).mp hz

theorem IsNoise.entropy_of_uniformLaw (hf : IsNoise v f) (hm : 0 < m)
    (heq : law f = uniformLaw m) : entropy f = log (2 * m) := by
  rw [uniformLaw_eq_symmetric] at heq
  have ha := hf.ae_eq_of_law_eq (Measurable.ite
    (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const)
    (by intro z; split <;> positivity) heq
  have h : (fun z => f z * log (f z)) =ᵐ[volume] (fun z => f z * log (1 / (2 * m))) := by
    filter_upwards [ha] with z hz
    rw [hz]
    split <;> simp
  rw [entropy, integral_congr_ae h, integral_mul_const, hf.integral, one_mul, one_div,
    log_inv, neg_neg]

theorem IsNoise.entropy_of_laplaceLaw (hf : IsNoise v f) (hm : 0 < m)
    (heq : law f = laplaceLaw m) : entropy f = log (2 * m) + 1 := by
  have ha := hf.ae_eq_of_law_eq (g := fun z => exp (-|z| / m) / (2 * m))
    (by fun_prop) (by intro z; positivity) heq
  have h : (fun z => f z * log (f z)) =ᵐ[volume]
      (fun z => -(f z * |z|) / m - f z * log (2 * m)) := by
    filter_upwards [ha] with z hz
    rw [hz, log_div (exp_pos _).ne' (by positivity), log_exp]
    ring
  have hi : Integrable (fun z => f z * |z|) := by
    apply hf.integrable_mul_iff.mpr
    simpa using hf.integrable_absMoment (k := 1) (Or.inl rfl)
  have h₁ : (∫ z, f z * |z|) = m := by
    rw [hf.integral_mul, heq]
    simpa using integral_laplaceLaw_abs_pow hm 1
  have hn : Integrable (fun z => -(f z * |z|) / m) := hi.neg.div_const m
  have hc := hf.integrable.mul_const (log (2 * m))
  rw [entropy, integral_congr_ae h, integral_sub hn hc,
    integral_div, integral_neg, h₁, integral_mul_const, hf.integral, neg_div,
    div_self hm.ne']
  ring

/-- The reverse implication in the equality characterization of Theorem 2.
It holds at every order, even though the inequality is restricted to orders
one and two. -/
theorem IsNoise.absMoment_eq_of_extremizer (hf : IsNoise v f) (k : ℕ)
    (heq : law f = uniformLaw (scale f) ∨ law f = laplaceLaw (scale f)) :
    absMoment f k = interpolatedMoment f k := by
  unfold absMoment interpolatedMoment
  rw [minEntropy_eq_log_two_mul_scale]
  rcases heq with heq | heq
  · rw [hf.entropy_of_uniformLaw hf.scale_pos heq, heq, integral_uniformLaw_abs_pow hf.scale_pos]
    simp
  · rw [hf.entropy_of_laplaceLaw hf.scale_pos heq, heq, integral_laplaceLaw_abs_pow hf.scale_pos]
    simp

end UnifBest
