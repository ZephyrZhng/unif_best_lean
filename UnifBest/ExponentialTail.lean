module

public import UnifBest.Flat
public import UnifBest.Truncated
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Superlevel lengths and entropy of exponential tails

At a given level we recover the truncated exponential in `eqn:TR`. The
equation for the tail entropy in `eqn:rate` holds for both bounded and
unbounded supports.
-/

public section

open MeasureTheory Real Set Filter

namespace UnifBest

variable {t p b : ℝ} {f : ℝ → ℝ}

/-- Formula for the conditional density on its original half-line. -/
theorem excessDensity_truncated (ht : 0 < t)
    (hf : ∀ z : ℝ, 1 - t ≤ z →
      2 * f z = if z ≤ 1 - t + t * b / p then exp (-(p / t) * (z - (1 - t))) else 0)
    {y : ℝ} (hy : 0 ≤ y) :
    excessDensity f (1 - t) y = if y ≤ b / p then exp (-p * y) else 0 := by
  rw [excessDensity, sub_sub_cancel, hf _ (le_add_of_nonneg_right (mul_nonneg ht.le hy)),
    add_sub_cancel_left]
  simp only [add_le_add_iff_left, mul_div_assoc t b p, mul_le_mul_iff_right₀ ht]
  rw [show -(p / t) * (t * y) = -p * y by field_simp]

/-- For a bounded support the endpoint at the cutoff may be included.
It does not change the length of a superlevel interval. -/
theorem excessLength_truncated (ht : 0 < t) (hp : 0 < p) (hb : 0 < b)
    (hp' : p = 1 - exp (-b))
    (hf : ∀ z : ℝ, 1 - t ≤ z →
      2 * f z = if z ≤ 1 - t + t * b / p then exp (-(p / t) * (z - (1 - t))) else 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : excessLength f (1 - t) r = truncated b r := by
  have he : {y | 0 < y ∧ r < excessDensity f (1 - t) y} =ᵐ[volume]
      Ioo 0 (truncated b r) := by
    filter_upwards [Measure.ae_ne volume (b / p)] with y hy
    change (0 < y ∧ r < excessDensity f (1 - t) y) ↔ 0 < y ∧ y < truncated b r
    apply and_congr_right
    intro hy'
    rw [excessDensity_truncated ht hf hy'.le, truncated, ← hp', lt_div_iff₀ hp,
      lt_min_iff]
    split
    · rename_i h
      have hlt := (lt_div_iff₀ hp).mp (h.lt_of_ne hy)
      rw [← log_lt_iff_lt_exp hr.1, and_iff_left hlt]
      constructor <;> intro h' <;> linarith
    · rename_i h
      have hle := (div_le_iff₀ hp).mp (le_of_not_ge h)
      simp [hr.1.not_gt, hle.not_gt]
  rw [excessLength, measureReal_congr he, Real.volume_real_Ioo, sub_zero,
    max_eq_left (truncated_nonneg hb hr)]

/-- For unbounded support, the excess length is the full waiting time. -/
theorem excessLength_exponential (ht : 0 < t)
    (hf : ∀ z : ℝ, 1 - t ≤ z → 2 * f z = exp (-(1 / t) * (z - (1 - t))))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : excessLength f (1 - t) r = -log r := by
  have he : {y | 0 < y ∧ r < excessDensity f (1 - t) y} = Ioo 0 (-log r) := by
    ext y
    apply and_congr_right
    intro hy
    rw [excessDensity, sub_sub_cancel, hf _ (le_add_of_nonneg_right (mul_nonneg ht.le hy.le)),
      add_sub_cancel_left, show -(1 / t) * (t * y) = -y by field_simp, ← log_lt_iff_lt_exp hr.1]
    constructor <;> intro h <;> linarith
  rw [excessLength, he, Real.volume_real_Ioo, sub_zero,
    max_eq_left (neg_nonneg.mpr (log_nonpos hr.1.le hr.2.le))]

namespace IsNoise

variable {v a : ℝ} (h : IsNoise v f)
include h

/-- The rate identity and bounds in `eqn:rate` need only the exponential
formula at points where the tail density is positive. -/
theorem exponential_rate (hhalf : f 0 = 1 / 2) (ha : 0 ≤ a) (ha' : a < 1)
    (hfa : f a = f 0) (hp : 0 < p) (hp' : p ≤ 1)
    (htail : ∀ z, a ≤ z → 0 < f z → 2 * f z = exp (-(p / (1 - a)) * (z - a))) :
    tailEntropy f a = p / 2 * (∫ u in Ioo (0 : ℝ) 1, excessLength f a u ^ 2) ∧
      tailEntropy f a ≤ p ∧ p ≤ 1 := by
  have ht := sub_pos.mpr ha'
  have hm := h.plateau_mass hhalf ha hfa
  have hs : 0 < tail f a := by linarith
  have he : (∫ y in Ioi (0 : ℝ), excessDensity f a y * log (excessDensity f a y)) =
      ∫ y in Ioi (0 : ℝ), (-p) * (excessDensity f a y * y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp [excessDensity]
    rcases (h.nonneg (a + (1 - a) * y)).eq_or_lt with hzero | hpos
    · simp [← hzero]
    rw [htail _ (le_add_of_nonneg_right (mul_nonneg ht.le (le_of_lt hy))) hpos,
      log_exp, add_sub_cancel_left, show -(p / (1 - a)) * ((1 - a) * y) = -p * y by field_simp]
    ring
  have hid : tailEntropy f a = p / 2 * (∫ u in Ioo (0 : ℝ) 1, excessLength f a u ^ 2) := by
    have h2 := h.excessLength_pow hhalf ha ha' hfa (k := 1) (by decide)
    have h1 := h.excessDensity_test hhalf ha ha' hfa (fun y => y)
    simp only [← mul_div_assoc, integral_div] at h1
    norm_num [tailMoment] at h2
    rw [← h.excessDensity_entropy hhalf ha ha' hfa, he, integral_const_mul, h1, h2, ← hm]
    field_simp
    ring
  refine ⟨hid, ?_, hp'⟩
  have h2 : (2 : ℝ) ^ tailEntropy f a ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (h.tail_initial ha hs).2.1
  rw [hid]
  exact (mul_le_mul_of_nonneg_left
    ((h.excessLength_moments hhalf ha ha' hfa).2.1.trans h2)
    (show 0 ≤ p / 2 by positivity)).trans_eq (by ring)

/-- Rate identity in terms of the truncated waiting time. -/
theorem truncated_rate (hhalf : f 0 = 1 / 2) (ht : 0 < t) (ht' : t ≤ 1)
    (hp : 0 < p) (hb : 0 < b) (hp' : p = 1 - exp (-b))
    (hf : ∀ z : ℝ, 1 - t ≤ z →
      2 * f z = if z ≤ 1 - t + t * b / p then exp (-(p / t) * (z - (1 - t))) else 0) :
    tailEntropy f (1 - t) = p / 2 * (∫ u in Ioo (0 : ℝ) 1, truncated b u ^ 2) ∧
      tailEntropy f (1 - t) ≤ p ∧ p ≤ 1 := by
  have hfa : f (1 - t) = f 0 := by
    have he := hf (1 - t) le_rfl
    rw [ite_eq_left (le_add_of_nonneg_right (by positivity)), sub_self, mul_zero, exp_zero] at he
    linarith
  have htail (z : ℝ) (hz : 1 - t ≤ z) (hz' : 0 < f z) :
      2 * f z = exp (-(p / (1 - (1 - t))) * (z - (1 - t))) := by
    rw [sub_sub_cancel]
    have he := hf z hz
    split at he
    · exact he
    · linarith
  have hE : (∫ u in Ioo (0 : ℝ) 1, truncated b u ^ 2) =
      ∫ u in Ioo (0 : ℝ) 1, excessLength f (1 - t) u ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp
    rw [excessLength_truncated ht hp hb hp' hf hu]
  rw [hE]
  exact h.exponential_rate hhalf (sub_nonneg.mpr ht') (sub_lt_self _ ht) hfa hp
    (by linarith [exp_pos (-b)]) htail

/-- The untruncated exponential realizes equality for the first three
moment bounds. -/
theorem exponential_moment (hhalf : f 0 = 1 / 2) (ht : 0 < t) (ht' : t ≤ 1)
    (hf : ∀ z : ℝ, 1 - t ≤ z → 2 * f z = exp (-(1 / t) * (z - (1 - t))))
    {k : ℕ} (hk : k ≤ 2) :
    (∫ u in Ioo (0 : ℝ) 1, excessLength f (1 - t) u ^ (k + 1)) = (k + 1).factorial := by
  have hfa : f (1 - t) = f 0 := by
    have he := hf (1 - t) le_rfl
    rw [sub_self, mul_zero, exp_zero] at he
    linarith
  have ha := sub_nonneg.mpr ht'
  have ha' := sub_lt_self (1 : ℝ) ht
  have hm := h.plateau_mass hhalf ha hfa
  rw [sub_sub_cancel] at hm
  have hg : (∫ y in Ioi (0 : ℝ), excessDensity f (1 - t) y * y ^ k) = k.factorial := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp [excessDensity]
    rw [add_sub_cancel_right, Real.rpow_natCast, sub_sub_cancel,
      hf _ (le_add_of_nonneg_right (mul_nonneg ht.le (le_of_lt hy))), add_sub_cancel_left,
      show -(1 / t) * (t * y) = -y by field_simp]
  rw [h.excessDensity_test hhalf ha ha' hfa (fun y => y ^ k), sub_sub_cancel] at hg
  simp only [div_pow, ← mul_div_assoc, integral_div] at hg
  rw [h.excessLength_pow hhalf ha ha' hfa hk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ← hg, tailMoment, sub_sub_cancel,
    show tail f (1 - t) = t / 2 by linarith, pow_succ]
  field_simp

/-- On the full half-line the normalized tail entropy is one. -/
theorem exponential_entropy (hhalf : f 0 = 1 / 2) (ht : 0 < t) (ht' : t ≤ 1)
    (hf : ∀ z : ℝ, 1 - t ≤ z → 2 * f z = exp (-(1 / t) * (z - (1 - t)))) :
    tailEntropy f (1 - t) = 1 := by
  have hfa : f (1 - t) = f 0 := by
    have he := hf (1 - t) le_rfl
    rw [sub_self, mul_zero, exp_zero] at he
    linarith
  have hr := (h.exponential_rate hhalf (sub_nonneg.mpr ht') (sub_lt_self _ ht)
    hfa one_pos le_rfl (fun z hz _ => by rw [sub_sub_cancel, hf z hz])).1
  have hm := h.exponential_moment hhalf ht ht' hf (k := 1) (by decide)
  norm_num [Nat.factorial] at hm
  rw [hr, hm]
  norm_num

end IsNoise

end UnifBest
