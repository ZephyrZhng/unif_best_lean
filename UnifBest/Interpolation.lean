module

public import UnifBest.Statements
public import UnifBest.Regularity
public import UnifBest.Comparison

/-!
# Returning to the original moments

Rewrite (6) in the exponential form used in the tail induction. The sharp
entropy inequality (7) is equivalent to the second-moment case of (6).
-/

public section

open Real MeasureTheory

namespace UnifBest

variable {v : ℝ} {f : ℝ → ℝ}

theorem minEntropy_eq_log_two_mul_scale (f : ℝ → ℝ) :
    minEntropy f = log (2 * scale f) := by
  unfold minEntropy scale
  rw [← log_inv]
  congr 1
  rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

theorem IsNoise.absMoment_two (hf : IsNoise v f) : absMoment f 2 = v ^ 2 / 3 := by
  simpa only [absMoment, sq_abs] using hf.secondMoment

private theorem geometricIdentity {m : ℝ} (hm : 0 < m) (k : ℕ) (a : ℝ) :
    (m ^ k / ((k : ℝ) + 1)) ^ (1 - a) * ((k.factorial : ℝ) * m ^ k) ^ a =
      m ^ k * exp (a * log (k + 1).factorial) / ((k : ℝ) + 1) := by
  have hk : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hp := div_pos (pow_pos hm k) (show 0 < (k : ℝ) + 1 by positivity)
  rw [Real.rpow_sub hp, Real.rpow_one, div_mul_eq_mul_div,
    mul_div_assoc, ← div_rpow (mul_pos hk (pow_pos hm k)).le hp.le]
  have hr : (k.factorial : ℝ) * m ^ k / (m ^ k / ((k : ℝ) + 1)) =
      ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [hr, rpow_def_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_comm _ a]
  ring

/-- The factor used at threshold zero in the induction (16). -/
theorem interpolatedMoment_eq (hm : 0 < scale f) (k : ℕ) :
    interpolatedMoment f k = scale f ^ k *
      exp ((entropy f - minEntropy f) * log (k + 1).factorial) / ((k : ℝ) + 1) :=
  geometricIdentity hm k _

/-- The second-moment bound (6) and the sharpened entropy bound (7)
are equivalent, so their equality cases agree. -/
theorem IsNoise.secondMoment_bound_iff (hf : IsNoise v f) (hv : 0 < v) :
    absMoment f 2 ≤ interpolatedMoment f 2 ↔
      (1 - log 6 / 2) * (entropy f - minEntropy f) ≤ entropy f - log (2 * v) := by
  have hm := hf.scale_pos
  rw [hf.absMoment_two, interpolatedMoment_eq hm, minEntropy_eq_log_two_mul_scale]
  norm_num [Nat.factorial]
  rw [div_le_div_iff_of_pos_right (by norm_num),
    ← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow,
    log_mul (by norm_num) hm.ne', log_mul (by norm_num) hv.ne']
  norm_num
  constructor <;> intro h <;> linarith only [h]

theorem IsNoise.secondMoment_eq_iff (hf : IsNoise v f) (hv : 0 < v) :
    absMoment f 2 = interpolatedMoment f 2 ↔
      (1 - log 6 / 2) * (entropy f - minEntropy f) = entropy f - log (2 * v) := by
  have hm := hf.scale_pos
  rw [hf.absMoment_two, interpolatedMoment_eq hm, minEntropy_eq_log_two_mul_scale]
  norm_num [Nat.factorial]
  rw [← log_injOn_pos.eq_iff (pow_pos hv 2)
    (mul_pos (pow_pos hm 2) (exp_pos _)),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow,
    log_mul (by norm_num) hm.ne', log_mul (by norm_num) hv.ne']
  norm_num
  constructor <;> intro h <;> linarith only [h]

theorem sharp_entropy_constant_pos : 0 < 1 - log 6 / 2 := by
  linarith only [log_six_lt_two]

end UnifBest
