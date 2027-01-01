module

public import UnifBest.JacobiFinite
public import UnifBest.Lambert
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The Jacobi triple product on the punctured complex plane

The finite products have coefficients converging to the reciprocal of
the Euler product. The product is nonzero, so these coefficients are
uniformly bounded. The Gaussian series then gives a summable majorant.
-/

public section
namespace UnifBest.Jacobi

open Filter Real
open scoped Topology

variable {q : ℝ} {z : ℂ}

private theorem summable_half {u : ℂ} (hu : ‖u‖ < 1) (z : ℂ) :
    Summable (fun n : ℕ => u ^ (n ^ 2) * z ^ n) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg u) hu).mul_const ‖z‖
  rw [zero_mul] at ht
  refine summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num) ?_
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  rw [show (n+1)^2 = n^2 + (2*n+1) by ring, pow_add, pow_succ z,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_pow u (2*n+1)]
  have hv := (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (norm_nonneg u) hu.le (by omega : n ≤ 2*n+1))
    (norm_nonneg z)).trans hn.le
  convert mul_le_mul_of_nonneg_right hv (mul_nonneg (norm_nonneg (u ^ (n^2))) (norm_nonneg (z ^ n))) using 1
  ring

theorem series_summable {u : ℂ} (hu : ‖u‖ < 1) (z : ℂ) : Summable (term u z) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [term, ← Int.natCast_pow, zpow_natCast] using summable_half hu z
  · simpa only [term, neg_sq, ← Int.natCast_pow, zpow_natCast, zpow_neg, inv_pow] using
      summable_half hu z⁻¹

private theorem fac_limit (hq : 0 < q) (hq' : q < 1) :
    Tendsto (fac q) atTop (𝓝 (Real.exp (-lambert (-2 * log q)) : ℂ)) := by
  have hx : 0 < -2 * log q := mul_pos_of_neg_of_neg (by norm_num) (log_neg hq hq')
  have ht := (lambert_summable hx).hasSum.tendsto_sum_nat.neg.rexp
  apply Tendsto.congr' _ (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)
  filter_upwards with n
  dsimp only [Function.comp_apply, fac]
  rw [← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [neg_neg, Real.exp_log (sub_pos.mpr (lambert_exp_lt_one hx i)),
    show -((i : ℝ)+1) * (-2 * log q) = ↑(2*(i+1)) * log q by push_cast; ring,
    Real.exp_natCast_mul, Real.exp_log hq, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow]

private theorem recip_limit {u L : ℂ} (h : Tendsto (fac u) atTop (𝓝 L)) (hL : L ≠ 0)
    (k : ℤ) : Tendsto (fun n : ℕ => recip u (n + k)) atTop (𝓝 L⁻¹) := by
  have ht : Tendsto (fun n : ℕ => ((n : ℤ) + k).toNat) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b + k.natAbs)] with n hn
    omega
  apply ((h.inv₀ hL).comp ht).congr'
  filter_upwards [eventually_ge_atTop k.natAbs] with n hn
  simp only [Function.comp_apply, recip, ite_eq_left (by omega : 0 ≤ (n:ℤ) + k)]

private theorem coeff_limit {u L : ℂ} (h : Tendsto (fac u) atTop (𝓝 L)) (hL : L ≠ 0)
    (k : ℤ) : Tendsto (fun n : ℕ => coeff u n n k) atTop (𝓝 L⁻¹) := by
  have he := ((h.comp (tendsto_id.atTop_add_atTop tendsto_id)).mul
    (recip_limit h hL (-k))).mul (recip_limit h hL k)
  simpa only [id_eq, Function.comp_def, ← sub_eq_add_neg, coeff,
    mul_inv_cancel₀ hL, one_mul] using he

private theorem coeff_bound {u L : ℂ} (h : Tendsto (fac u) atTop (𝓝 L)) (hL : L ≠ 0) :
    ∃ C : ℝ, ∀ n k, ‖coeff u n n k‖ ≤ C := by
  obtain ⟨A, hA⟩ := h.norm.bddAbove_range
  obtain ⟨B, hB⟩ := (h.inv₀ hL).norm.bddAbove_range
  have hr : ∀ i, ‖recip u i‖ ≤ B := by
    intro i
    rw [recip]
    split
    · exact hB (Set.mem_range_self _)
    · rw [norm_zero]
      exact (norm_nonneg ((fac u 0)⁻¹)).trans (hB (Set.mem_range_self 0))
  refine ⟨A * B * B, fun n k => ?_⟩
  rw [coeff, norm_mul, norm_mul]
  have ha : ‖fac u (n+n)‖ ≤ A := hA (Set.mem_range_self _)
  exact mul_le_mul (mul_le_mul ha (hr _) (norm_nonneg _) ((norm_nonneg _).trans ha))
    (hr _) (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans ha) ((norm_nonneg _).trans (hr 0)))

theorem triple_product_limit (hq : 0 < q) (hq' : q < 1) (hz : z ≠ 0) :
    Tendsto (fun n => fac q n * (factors q z n * factors q z⁻¹ n))
      atTop (𝓝 (∑' k : ℤ, term q z k)) := by
  let L : ℂ := Real.exp (-lambert (-2 * log q))
  have hL : L ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hf := fac_limit hq hq'
  have hu : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq] using hq'
  obtain ⟨C, hC⟩ := coeff_bound hf hL
  have hp : Tendsto (fun n => poly q z n n) atTop (𝓝 (L⁻¹ * ∑' k : ℤ, term q z k)) := by
    rw [← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence
      ((series_summable hu z).norm.mul_left C) (fun k => ?_) (Eventually.of_forall fun n k => ?_)
    · exact (coeff_limit hf hL k).mul_const _
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC n k) (norm_nonneg _)
  have hh : Tendsto (fun n => fac q n * poly q z n n) atTop (𝓝 (L * (L⁻¹ * ∑' k, term q z k))) :=
    hf.mul hp
  simpa only [mul_inv_cancel_left₀ hL, finite_product hu (Complex.ofReal_ne_zero.mpr hq.ne') hz] using hh

private theorem factors_limit (hq : 0 < q) (hq' : q < 1)
    (hne : ∀ i : ℕ, 1 + (q : ℂ) ^ (2*i+1) * z ≠ 0) :
    Tendsto (fun n => ‖factors q z n‖) atTop
      (𝓝 (exp (∑' i : ℕ, log ‖1 + (q : ℂ) ^ (2*i+1) * z‖))) := by
  have hs : Summable (fun i : ℕ => ‖(q : ℂ) ^ (2*i+1) * z‖) := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq,
      pow_succ, pow_mul]
    exact ((summable_geometric_of_lt_one (sq_nonneg q)
      (pow_lt_one₀ hq.le hq' (by decide : 2 ≠ 0))).mul_right q).mul_right _
  apply Tendsto.congr' _ (hs.summable_log_norm_one_add.hasSum.tendsto_sum_nat.rexp)
  filter_upwards with n
  simp only [factors, norm_prod, Real.exp_sum, Real.exp_log (norm_pos_iff.mpr (hne _))]

/-- Logarithmic form of the triple product away from its zeros. -/
theorem log_triple_product (hq : 0 < q) (hq' : q < 1) (hz : z ≠ 0)
    (hf : ∀ i : ℕ, 1 + (q : ℂ) ^ (2*i+1) * z ≠ 0)
    (hg : ∀ i : ℕ, 1 + (q : ℂ) ^ (2*i+1) * z⁻¹ ≠ 0) :
    log ‖∑' k, term q z k‖ = -lambert (-2 * log q) +
      (∑' i : ℕ, log ‖1 + (q : ℂ) ^ (2*i+1) * z‖) +
      (∑' i : ℕ, log ‖1 + (q : ℂ) ^ (2*i+1) * z⁻¹‖) := by
  have h := (triple_product_limit hq hq' hz).norm
  simp only [norm_mul] at h
  have he := tendsto_nhds_unique h ((fac_limit hq hq').norm.mul
    ((factors_limit hq hq' hf).mul (factors_limit hq hq' hg)))
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    ← Real.exp_add, ← Real.exp_add, Real.log_exp, add_assoc]

end UnifBest.Jacobi
