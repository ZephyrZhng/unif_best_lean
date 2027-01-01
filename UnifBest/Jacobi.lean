module

public import UnifBest.JacobiLimit
public import UnifBest.Theta
import Mathlib.Tactic.Ring

/-!
# The two specializations of the Jacobi product

On the unit circle the two factors have equal norms. For a real spatial
coordinate they give two real positive logarithms with opposite shifts.
-/

public section

open Real
namespace UnifBest
open Jacobi

private theorem circle_nonzero {q : ℝ} (hq : 0 < q) (hq' : q < 1) {z : ℂ} (hz : ‖z‖ = 1)
    (i : ℕ) : 1 + (q : ℂ) ^ (2*i+1) * z ≠ 0 := by
  have h : ‖(q : ℂ) ^ (2*i+1) * z‖ < 1 := by
    rw [norm_mul, hz, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact pow_lt_one₀ hq.le hq' (by omega)
  intro he
  rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at h
  exact lt_irrefl _ h

theorem jacobi_circle (q : ℝ) (hq : 0 < q) (hq' : q < 1) (z : ℂ) (hz : ‖z‖ = 1) :
    log ‖∑' k : ℤ, (q : ℂ) ^ (k ^ 2 : ℤ) * z ^ k‖ =
      -lambert (-2 * log q) + (∑' n : ℕ, 2 * log ‖1 + (q : ℂ) ^ (2*n+1) * z‖) := by
  have he (i : ℕ) : ‖1 + (q : ℂ) ^ (2*i+1) * z⁻¹‖ = ‖1 + (q : ℂ) ^ (2*i+1) * z‖ := by
    rw [Complex.inv_eq_conj hz, ← Complex.norm_conj (1 + _ * z)]
    simp
  have ht := log_triple_product hq hq' (norm_ne_zero_iff.mp (by rw [hz]; norm_num))
    (circle_nonzero hq hq' hz) (circle_nonzero hq hq' (by rw [norm_inv, hz, inv_one]))
  simp only [term, he, add_assoc, ← two_mul] at ht
  rwa [tsum_mul_left]

private theorem spatial_sum (r y : ℝ) :
    ∑' k : ℤ, term (exp (-4*r)) (exp (-4*r*y)) k =
      ((exp (r * y ^ 2) * theta r 1 y : ℝ) : ℂ) := by
  rw [theta, ← tsum_mul_left, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  rw [term, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_mul,
    ← exp_intCast_mul, ← exp_intCast_mul, ← exp_add, ← exp_add]
  push_cast
  ring_nf

private theorem spatial_factor (r y : ℝ) (n : ℕ) :
    1 + (exp (-4*r) : ℂ) ^ (2*n+1) * (exp (-4*r*y) : ℂ) =
      ((1 + exp (-4*r * (2*(n : ℝ)+1+y)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← exp_natCast_mul, ← exp_add]
  push_cast
  ring_nf

private theorem spatial_nonzero (r y : ℝ) (n : ℕ) :
    1 + (exp (-4*r) : ℂ) ^ (2*n+1) * (exp (-4*r*y) : ℂ) ≠ 0 := by
  rw [spatial_factor]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private theorem spatial_log (r y : ℝ) (n : ℕ) :
    log ‖1 + (exp (-4*r) : ℂ) ^ (2*n+1) * (exp (-4*r*y) : ℂ)‖ =
      log (1 + exp (-4*r * (2*(n : ℝ)+1+y))) := by
  rw [spatial_factor, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem jacobi_spatial {ρ : ℝ} (hρ : 0 < ρ) (y : ℝ) :
    uniformLoss ρ 1 y = -lambert (8 * ρ) +
      (∑' n : ℕ, log (1 + exp (-4 * ρ * (2 * (n : ℝ) + 1 + y)))) +
      (∑' n : ℕ, log (1 + exp (-4 * ρ * (2 * (n : ℝ) + 1 - y)))) := by
  have hi : (exp (-4*ρ*y) : ℂ)⁻¹ = (exp (-4*ρ*(-y)) : ℂ) := by
    rw [mul_neg, exp_neg, Complex.ofReal_inv]
  have hp := log_triple_product (exp_pos (-4*ρ)) (exp_lt_one_iff.mpr (by linarith))
    (Complex.ofReal_ne_zero.mpr (exp_pos (-4*ρ*y)).ne') (spatial_nonzero ρ y)
    (by rw [hi]; exact spatial_nonzero ρ (-y))
  have ht := theta_pos hρ zero_lt_one y
  rw [spatial_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    log_mul (exp_pos _).ne' ht.ne', log_exp, log_exp, show -2 * (-4*ρ) = 8*ρ by ring,
    hi] at hp
  simpa only [uniformLoss, spatial_log, sub_eq_add_neg] using hp

end UnifBest
