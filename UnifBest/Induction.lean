module

public import UnifBest.Flow
public import UnifBest.Slope
public import UnifBest.TailMoments
public import UnifBest.TailComparison
public import UnifBest.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The moment induction (16)

All quantities here refer to the original positive half of the density,
before rescaling. The case k = 0 is an identity. For the next two steps,
the derivative of the left side involves only the preceding moment.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace UnifBest

def momentMajorant (f : ℝ → ℝ) (k : ℕ) (b : ℝ) : ℝ :=
  tail f b * tailScale f b ^ k * exp (tailEntropy f b * log (k + 1).factorial)

/-- The scalar factor of the negative derivative at order n + 1. -/
def decayFactor (n : ℕ) (x q : ℝ) : ℝ :=
  exp (x * log (n + 2).factorial) *
    (n + 2 - (n + 1 : ℝ) * q - (x - q) * log (n + 2).factorial)

private theorem decayFactor_bounds {n : ℕ} (hn : n = 0 ∨ n = 1)
    {x q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hq : q ≤ x * (2 - x)) :
    (n + 2 : ℝ) * exp (x * log (n + 1).factorial) ≤ decayFactor n x q ∧
    (0 < x → x < 1 →
      (n + 2 : ℝ) * exp (x * log (n + 1).factorial) < decayFactor n x q) := by
  rcases hn with rfl | rfl
  · norm_num [decayFactor, Nat.factorial]
    exact ⟨tailComparison_one hx hx' hq, fun hx₀ hx₁ => tailComparison_one_strict hx₀ hx₁ hq⟩
  · norm_num [decayFactor, Nat.factorial]
    exact ⟨tailComparison_two hx hx' hq, fun hx₀ hx₁ => tailComparison_two_strict hx₀ hx₁ hq⟩

namespace IsNoise

variable {v b : ℝ} {f : ℝ → ℝ} (h : IsNoise v f)
include h

/-- The strengthened entropy and initial slope bounds (13). -/
theorem tail_initial (hb : 0 ≤ b) (hs : 0 < tail f b) :
    0 ≤ tailEntropy f b ∧ tailEntropy f b ≤ 1 ∧ 0 ≤ tailSlope f b ∧
      tailSlope f b ≤ tailEntropy f b * (2 - tailEntropy f b) :=
  (tailEntropy_of_cdf h.measurable h.nonneg h.integrable.integrableOn
    (h.pos_of_tail hb hs) hs (h.tailSlope_nonneg hb hs) (h.tail_cdf hb hs)).1

theorem momentMajorant_rightDeriv (n : ℕ) (hb : 0 ≤ b) (hs : 0 < tail f b) :
    HasDerivWithinAt (momentMajorant f (n + 1))
      (-(tail f b * tailScale f b ^ n * decayFactor n (tailEntropy f b) (tailSlope f b)))
      (Ioi b) b := by
  have ht := tail_hasDerivAt h.integrable (h.continuousAt (h.interior_of_tail hb hs))
  have hd := (h.tailScale_rightDeriv hb hs).pow (n + 1)
  have he := ((h.tailEntropy_rightDeriv hb hs).mul_const (log (n + 2).factorial)).exp
  have hscale := h.tailScale_pos hb hs
  have hid : f b * tailScale f b = tail f b := mul_div_cancel₀ _ (h.pos_of_tail hb hs).ne'
  convert (ht.hasDerivWithinAt.mul hd).mul he using 1
  · rfl
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    decayFactor, pow_succ]
  field_simp
  linear_combination hid

/-- The decrease of the majorant dominates the decrease of the moment.
Contact forces the entropy to be at an endpoint. -/
private theorem compare_decay {n : ℕ} (hn : n = 0 ∨ n = 1)
    (hb : 0 ≤ b) (hs : 0 < tail f b)
    (prev : (n + 1 : ℝ) * tailMoment f n b ≤ momentMajorant f n b) :
    let a := (n + 2 : ℝ) * ((n + 1 : ℝ) * tailMoment f n b)
    let d := tail f b * tailScale f b ^ n * decayFactor n (tailEntropy f b) (tailSlope f b)
    a ≤ d ∧ (d = a → tailEntropy f b = 0 ∨ tailEntropy f b = 1) := by
  obtain ⟨hx, hx', _, hq⟩ := h.tail_initial hb hs
  obtain ⟨hle, hlt⟩ := decayFactor_bounds hn hx hx' hq
  have hp := mul_pos hs (pow_pos (h.tailScale_pos hb hs) n)
  have hprev := mul_le_mul_of_nonneg_left prev (show (0 : ℝ) ≤ n + 2 by positivity)
  rw [momentMajorant, mul_left_comm _ (tail f b * tailScale f b ^ n)] at hprev
  refine ⟨hprev.trans (mul_le_mul_of_nonneg_left hle hp.le), fun he => ?_⟩
  rcases hx.eq_or_lt with heq | hx
  · exact Or.inl heq.symm
  rcases hx'.eq_or_lt with heq | hx'
  · exact Or.inr heq
  exact ((hprev.trans_lt (mul_lt_mul_of_pos_left (hlt hx hx') hp)).ne he.symm).elim

private theorem induction_step {n : ℕ} (hn : n = 0 ∨ n = 1)
    (prev : ∀ y, 0 ≤ y → 0 < tail f y →
      (n + 1 : ℝ) * tailMoment f n y ≤ momentMajorant f n y)
    (hb : 0 ≤ b) (hs : 0 < tail f b) :
    (n + 2 : ℝ) * tailMoment f (n + 1) b ≤ momentMajorant f (n + 1) b ∧
    ((n + 2 : ℝ) * tailMoment f (n + 1) b = momentMajorant f (n + 1) b →
      tailEntropy f b = 0 ∨ tailEntropy f b = 1) := by
  have hk : n + 1 = 1 ∨ n + 1 = 2 := by omega
  have hc := (h.tailMoment_continuous hk).const_mul (n + 2 : ℝ)
  have ht := (h.tailMoment_tendsto_zero hk).const_mul (n + 2 : ℝ)
  rw [mul_zero] at ht
  have hd (y : ℝ) (hy : 0 ≤ y) (hty : 0 < tail f y) :
      HasDerivWithinAt (fun t => (n + 2 : ℝ) * tailMoment f (n + 1) t)
        (-((n + 2 : ℝ) * ((n + 1 : ℝ) * tailMoment f n y))) (Ioi y) y := by
    have hcy := h.continuousAt (h.interior_of_tail hy hty)
    rw [← mul_neg]
    apply HasDerivWithinAt.const_mul
    rcases hn with rfl | rfl
    · simpa [tailMoment, tail] using (h.tailMoment_one_deriv hcy).hasDerivWithinAt
    · norm_num
      rw [← neg_mul]
      exact (h.tailMoment_two_deriv hcy).hasDerivWithinAt
  have hcomp := tail_comparison (tail_antitone h.integrable h.nonneg)
    (tail_continuous h.integrable) hc ht
    (fun y hy hpos => h.tail_pos_of_moment hy (pos_of_mul_pos_right hpos (by positivity)))
    (fun y hy hty => mul_nonneg
      (mul_nonneg hty.le (pow_nonneg (h.tailScale_pos hy hty).le (n + 1))) (exp_pos _).le)
    (fun y hy hty => (((tail_continuous h.integrable).continuousAt.mul
      ((h.continuousAt_tailScale hy hty).pow (n + 1))).mul
      (((h.continuousAt_tailEntropy hy hty).mul continuousAt_const).rexp)))
    hd (fun _ hy hty => h.momentMajorant_rightDeriv n hy hty)
    (fun y hy hty => neg_le_neg (h.compare_decay hn hy hty (prev y hy hty)).1) hb hs
  exact ⟨hcomp.1, fun he => (h.compare_decay hn hb hs (prev b hb hs)).2 (neg_inj.mp (hcomp.2 he))⟩

/-- Equation (16), with the necessary condition for equality at each order. -/
theorem tail_moment_and_contact {k : ℕ} (hk : k = 1 ∨ k = 2) {b : ℝ}
    (hb : 0 ≤ b) (hs : 0 < tail f b) :
    (k + 1 : ℝ) * tailMoment f k b ≤ momentMajorant f k b ∧
    ((k + 1 : ℝ) * tailMoment f k b = momentMajorant f k b →
      tailEntropy f b = 0 ∨ tailEntropy f b = 1) := by
  have base (y : ℝ) (_ : 0 ≤ y) (_ : 0 < tail f y) :
      ((0 : ℕ) + 1 : ℝ) * tailMoment f 0 y ≤ momentMajorant f 0 y := by
    simp [tailMoment, momentMajorant, tail]
  have first {t : ℝ} (ht : 0 ≤ t) (hft : 0 < tail f t) := h.induction_step (Or.inl rfl) base ht hft
  rcases hk with rfl | rfl
  · simpa [one_add_one_eq_two] using first hb hs
  · have second := h.induction_step (Or.inr rfl)
      (fun _ hy hty => by simpa [one_add_one_eq_two] using (first hy hty).1) hb hs
    norm_num at second ⊢
    exact second

theorem tail_moment {k : ℕ} (hk : k = 1 ∨ k = 2) {b : ℝ} (hb : 0 ≤ b) (hs : 0 < tail f b) :
    (k + 1 : ℝ) * tailMoment f k b ≤ momentMajorant f k b :=
  (h.tail_moment_and_contact hk hb hs).1

end IsNoise
end UnifBest
