module

public import UnifBest.Theta
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Fourier representation of the periodized Gaussian

Apply Poisson summation to the quadratic exponential with a purely
imaginary linear coefficient. The shift on the real Gaussian side is
negative, which is immaterial by evenness.
-/

public section

open Real
open Complex (I)

namespace UnifBest

variable {l v : ℝ}

/-- Poisson summation in the normalization of Lemma 5. -/
theorem theta_fourier (hl : 0 < l) (hv : 0 < v) (s : ℝ) :
    (∑' k : ℤ, (exp (-(π ^ 2) / (4 * l * v ^ 2)) : ℂ) ^ (k ^ 2 : ℤ) *
      Complex.exp ((π * s / v : ℝ) * I) ^ k) =
      ((1 / √(π / (4 * l * v ^ 2)) * theta l v s : ℝ) : ℂ) := by
  let a := π / (4 * l * v ^ 2)
  let b : ℂ := (s : ℂ) / (2 * v) * I
  have ha : 0 < a := by unfold a; positivity
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hp := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) ha b
  have ht (k : ℤ) :
      (exp (-(π ^ 2) / (4 * l * v ^ 2)) : ℂ) ^ (k ^ 2 : ℤ) *
        Complex.exp ((π * s / v : ℝ) * I) ^ k =
      Complex.exp (-π * (a : ℂ) * k ^ 2 + 2 * π * b * k) := by
    rw [Complex.ofReal_exp, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul, ← Complex.exp_add]
    unfold a b
    push_cast
    congr 1
    field_simp
  have hb : I * b = -(s : ℂ) / (2 * v) := by
    unfold b
    rw [mul_left_comm, ← sq, Complex.I_sq]
    ring
  have hu (k : ℤ) : Complex.exp (-π / (a : ℂ) * (k + I * b) ^ 2) =
      (exp (-l * (-s + 2 * (k : ℝ) * v) ^ 2) : ℂ) := by
    rw [hb, Complex.ofReal_exp]
    unfold a
    push_cast
    congr 1
    field_simp
    ring
  simp only [ht, hp, hu]
  have hc : ((1 / √a : ℝ) : ℂ) = 1 / (a : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow ha.le, Complex.ofReal_div 1 2, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← theta_even l v s, Complex.ofReal_mul, hc, theta, Complex.ofReal_tsum]

end UnifBest
