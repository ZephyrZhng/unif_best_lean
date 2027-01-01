module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Finite Jacobi identity

We expand a product with `m` factors in `z` and `n` in its inverse. The
coefficient of the term indexed by `k` is a Gaussian binomial coefficient
times `q^(k²)`. Extending the reciprocal factorial by zero to negative
indices makes Pascal's recurrence valid at both ends of the sum.
-/

@[expose] public section
noncomputable section
namespace UnifBest.Jacobi

def fac (q : ℂ) (n : ℕ) := ∏ i ∈ Finset.range n, (1 - q ^ (2 * (i + 1)))
def recip (q : ℂ) (i : ℤ) := if 0 ≤ i then (fac q i.toNat)⁻¹ else 0
def coeff (q : ℂ) (m n : ℕ) (k : ℤ) :=
  fac q (m + n) * recip q (m - k) * recip q (n + k)
def term (q z : ℂ) (k : ℤ) := q ^ (k ^ 2) * z ^ k
def poly (q z : ℂ) (m n : ℕ) := ∑' k : ℤ, coeff q m n k * term q z k
def factors (q z : ℂ) (m : ℕ) := ∏ i ∈ Finset.range m, (1 + q ^ (2*i+1) * z)

variable {q z : ℂ}

theorem fac_ne (hq : ‖q‖ < 1) (n : ℕ) : fac q n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro h
  have hu := pow_lt_one₀ (norm_nonneg q) hq (show 2 * (i + 1) ≠ 0 by omega)
  rw [← norm_pow, ← h, norm_one] at hu
  exact lt_irrefl _ hu

theorem recip_step (hq : ‖q‖ < 1) (i : ℤ) :
    recip q (i - 1) = (1 - q ^ (2 * i)) * recip q i := by
  rcases lt_trichotomy i 0 with h | rfl | h
  · simp [recip, show ¬ 1 ≤ i by omega, h.not_ge]
  · simp [recip]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ↑(n + 1) := ⟨(i - 1).toNat, by omega⟩
  rw [recip, recip, ite_eq_left (by omega), ite_eq_left (by omega),
    show ((↑(n + 1) : ℤ) - 1).toNat = n by omega, Int.toNat_natCast,
    show (2 : ℤ) * ↑(n + 1) = ↑(2 * (n + 1)) by omega, zpow_natCast]
  have hne : 1 - q ^ (2 * (n + 1)) ≠ 0 := by
    have h := fac_ne hq (n+1)
    rw [fac, Finset.prod_range_succ] at h
    exact right_ne_zero_of_mul h
  rw [show fac q (n+1) = fac q n * (1 - q ^ (2 * (n+1))) from Finset.prod_range_succ _ n,
    mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

theorem coeff_step (hq : ‖q‖ < 1) (hq' : q ≠ 0) (m n : ℕ) (k : ℤ) :
    coeff q (m+1) n k = coeff q m n k +
      q ^ (2 * (↑(m + 1) - k)) * coeff q m n (k - 1) := by
  unfold coeff
  rw [show m + 1 + n = m + n + 1 by omega,
    show fac q (m+n+1) = fac q (m+n) * (1 - q ^ (2 * (m+n+1))) from
      Finset.prod_range_succ _ (m+n),
    show (m : ℤ) - k = (↑(m+1) - k) - 1 by omega,
    show (m : ℤ) - (k-1) = ↑(m+1) - k by omega,
    show (n : ℤ) + (k-1) = (n+k) - 1 by omega,
    recip_step hq, recip_step hq,
    ← zpow_natCast, show (↑(2 * (m+n+1)) : ℤ) = 2 * (↑(m+1) - k) + 2 * (n+k) by omega,
    zpow_add₀ hq']
  ring

private theorem coeff_zero (q : ℂ) {m n : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(n : ℤ)) m) : coeff q m n k = 0 := by
  rw [Finset.mem_Icc] at hk
  unfold coeff recip
  split <;> split <;> first | omega | ring

private theorem poly_summable (q z : ℂ) (m n : ℕ) :
    Summable (fun k => coeff q m n k * term q z k) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) m)
    fun k hk => by rw [coeff_zero q hk, zero_mul]

private theorem term_step (hq' : q ≠ 0) (hz : z ≠ 0) (m : ℕ) (k : ℤ) :
    q ^ (2 * (↑(m + 1) - k)) * term q z k =
      (q ^ (2*m+1) * z) * term q z (k-1) := by
  have he : 2 * ((↑(m+1) : ℤ) - k) + k^2 = ↑(2*m+1) + (k-1)^2 := by
    push_cast
    ring
  have hz' : z * z ^ (k-1) = z ^ k := by
    simpa only [zpow_one, show 1 + (k - 1) = k by omega] using (zpow_add₀ hz 1 (k-1)).symm
  unfold term
  rw [← mul_assoc, ← zpow_add₀ hq', he, zpow_add₀ hq', zpow_natCast, mul_mul_mul_comm
    (q ^ (2*m+1)) z _ _, hz']

private theorem poly_step (hq : ‖q‖ < 1) (hq' : q ≠ 0) (hz : z ≠ 0) (m n : ℕ) :
    poly q z (m+1) n = (1 + q ^ (2*m+1) * z) * poly q z m n := by
  let e := Equiv.subRight (1 : ℤ)
  let g := fun k => coeff q m n k * term q z k
  have hg : Summable g := poly_summable q z m n
  rw [poly, poly, add_mul, one_mul, ← tsum_mul_left, ← e.tsum_eq (fun k =>
    q ^ (2*m+1) * z * g k)]
  refine Eq.trans ?_ (hg.tsum_add ((hg.comp_injective e.injective).mul_left (q ^ (2*m+1) * z)))
  apply tsum_congr
  intro k
  change _ = coeff q m n k * term q z k + _ * (coeff q m n (k - 1) * term q z (k-1))
  rw [coeff_step hq hq', add_mul, mul_comm (q ^ (_ : ℤ)) (coeff _ _ _ _),
    mul_assoc, term_step hq' hz]
  ring

private theorem poly_zero (q z : ℂ) : poly q z 0 0 = 1 := by
  rw [poly, tsum_eq_single 0]
  · simp [coeff, fac, recip, term]
  · intro k hk
    rw [coeff_zero q (by rw [Finset.mem_Icc]; omega), zero_mul]

private theorem poly_swap (q z : ℂ) (m n : ℕ) : poly q z m n = poly q z⁻¹ n m := by
  rw [poly, poly, ← (Equiv.neg ℤ).tsum_eq (fun k => coeff q n m k * term q z⁻¹ k)]
  apply tsum_congr
  intro k
  simp only [Equiv.neg_apply, coeff, term, neg_sq, inv_zpow, zpow_neg, inv_inv,
    sub_neg_eq_add, ← sub_eq_add_neg, Nat.add_comm n m]
  ring

private theorem poly_mul (hq : ‖q‖ < 1) (hq' : q ≠ 0) (hz : z ≠ 0) (m n : ℕ) :
    poly q z m n = factors q z m * poly q z 0 n := by
  induction m with
  | zero => simp [factors]
  | succ m ih =>
    rw [poly_step hq hq' hz, ih, factors, factors, Finset.prod_range_succ]
    ring

theorem finite_product (hq : ‖q‖ < 1) (hq' : q ≠ 0) (hz : z ≠ 0) (m n : ℕ) :
    poly q z m n = factors q z m * factors q z⁻¹ n := by
  rw [poly_mul hq hq' hz, poly_swap q z 0 n, poly_mul hq hq' (inv_ne_zero hz) n 0,
    poly_zero, mul_one]

end UnifBest.Jacobi
