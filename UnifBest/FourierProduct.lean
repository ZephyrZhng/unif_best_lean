module

public import UnifBest.ThetaFourier
public import UnifBest.Jacobi
public import UnifBest.UniformChannel
public import UnifBest.Split
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier product, monotonicity and mean of the log theta function

In the product on the unit circle, each conjugate pair contributes
a logarithm that decreases from angle zero to angle π and has mean
zero over a full period. A geometric majorant justifies integrating
the logarithmic series.
-/

@[expose] public section

open Real MeasureTheory Set
open Complex (I)

noncomputable section
namespace UnifBest

/-- The logarithmic contribution of one conjugate pair to the product. -/
def circleTerm (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  2 * log ‖1 + (q : ℂ) ^ (2 * n + 1) * Complex.exp (x * I)‖

variable {q : ℝ}

private theorem one_add_norm_lower (z : ℂ) : 1 - ‖z‖ ≤ ‖1 + z‖ := by
  simpa using norm_sub_norm_le (1 : ℂ) (-z)

private theorem circleTerm_norm (hq : 0 < q) (n : ℕ) (x : ℝ) :
    ‖(q : ℂ) ^ (2 * n + 1) * Complex.exp (x * I)‖ = q ^ (2 * n + 1) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem circleTerm_pos (hq : 0 < q) (hq' : q < 1) (n : ℕ) (x : ℝ) :
    0 < ‖1 + (q : ℂ) ^ (2 * n + 1) * Complex.exp (x * I)‖ := by
  refine lt_of_lt_of_le ?_ (one_add_norm_lower _)
  rw [circleTerm_norm hq]
  exact sub_pos.mpr (pow_lt_one₀ hq.le hq' (by omega))

theorem circleTerm_continuous (hq : 0 < q) (hq' : q < 1) (n : ℕ) :
    Continuous (circleTerm q n) := by
  unfold circleTerm
  exact continuous_const.mul ((show Continuous (fun x : ℝ =>
    ‖1 + (q : ℂ) ^ (2 * n + 1) * Complex.exp (x * I)‖) by fun_prop).log
      (fun x => (circleTerm_pos hq hq' n x).ne'))

private theorem circleTerm_bound (hq : 0 < q) (hq' : q < 1) (n : ℕ) (x : ℝ) :
    ‖circleTerm q n x‖ ≤ 2 / (1 - q) * q ^ n := by
  let z := (q : ℂ) ^ (2 * n + 1) * Complex.exp (x * I)
  have hz : ‖z‖ ≤ q ^ n := (circleTerm_norm hq n x).le.trans
    (pow_le_pow_of_le_one hq.le hq'.le (by omega))
  have hqz : ‖z‖ ≤ q := by
    rw [show ‖z‖ = _ from circleTerm_norm hq n x]
    simpa using pow_le_pow_of_le_one hq.le hq'.le (show 1 ≤ 2 * n + 1 by omega)
  have hd := sub_pos.mpr hq'
  have hl : 1 - q ≤ ‖1 + z‖ := (sub_le_sub_left hqz 1).trans (one_add_norm_lower z)
  have hp := hd.trans_le hl
  have hi : |log ‖1 + z‖| ≤ q ^ n / (1 - q) := by
    apply abs_le.mpr
    constructor
    · rw [neg_le, ← Real.log_inv]
      refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
      rw [inv_eq_one_div, div_sub_one hp.ne', div_le_div_iff₀ hp hd]
      exact (mul_le_mul_of_nonneg_right (show 1 - ‖1 + z‖ ≤ q ^ n by
        linarith only [one_add_norm_lower z, hz]) hd.le).trans
        (mul_le_mul_of_nonneg_left hl (by positivity))
    · refine (Real.log_le_sub_one_of_pos hp).trans ?_
      have hu := norm_add_le (1 : ℂ) z
      rw [norm_one] at hu
      exact (show ‖1 + z‖ - 1 ≤ q ^ n by linarith only [hu, hz]).trans
        (le_div_iff₀ hd |>.mpr (mul_le_of_le_one_right (by positivity) (by linarith)))
  rw [circleTerm, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  exact (mul_le_mul_of_nonneg_left hi two_pos.le).trans_eq (by ring)

theorem circleTerm_summable (hq : 0 < q) (hq' : q < 1) (x : ℝ) :
    Summable (fun n => circleTerm q n x) :=
  ((summable_geometric_of_lt_one hq.le hq').mul_left (2 / (1 - q))).of_norm_bounded
    (fun n => circleTerm_bound hq hq' n x)

/-- Absolute convergence of the angular part in the unit-circle product. -/
theorem circleTerm_summable_unit (hq : 0 < q) (hq' : q < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    Summable (fun n : ℕ => 2 * log ‖1 + (q : ℂ) ^ (2 * n + 1) * z‖) := by
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at he
  simpa only [circleTerm, he] using circleTerm_summable hq hq' z.arg

theorem circleTerm_tsum_continuous (hq : 0 < q) (hq' : q < 1) :
    Continuous (fun x => ∑' n, circleTerm q n x) :=
  continuous_tsum (circleTerm_continuous hq hq')
    ((summable_geometric_of_lt_one hq.le hq').mul_left (2 / (1 - q)))
    (circleTerm_bound hq hq')

private theorem circleTerm_sq (hq : 0 < q) (n : ℕ) (x : ℝ) :
    ‖1 + (q : ℂ) ^ (2 * n + 1) * Complex.exp (x * I)‖ ^ 2 =
      1 + (q ^ (2 * n + 1)) ^ 2 + 2 * (q ^ (2 * n + 1) * cos x) := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
    Complex.normSq_eq_norm_sq, circleTerm_norm hq, one_mul, Complex.conj_re,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem circleTerm_antitone (hq : 0 < q) (hq' : q < 1) (n : ℕ) :
    AntitoneOn (circleTerm q n) (Icc 0 π) := by
  intro x hx y hy hxy
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply Real.log_le_log (circleTerm_pos hq hq' n y)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), circleTerm_sq hq, circleTerm_sq hq]
  have h := Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy
  gcongr

theorem circleTerm_tsum_antitone (hq : 0 < q) (hq' : q < 1) :
    AntitoneOn (fun x => ∑' n, circleTerm q n x) (Icc 0 π) := by
  intro x hx y hy hxy
  exact (circleTerm_summable hq hq' y).tsum_le_tsum
    (fun n => circleTerm_antitone hq hq' n hx hy hxy) (circleTerm_summable hq hq' x)

/-- The harmonic mean value property, on the unit disk, for one factor. -/
theorem circleTerm_integral (hq : 0 < q) (hq' : q < 1) (n : ℕ) :
    ∫ x in -π..π, circleTerm q n x = 0 := by
  let a := (q : ℂ) ^ (2 * n + 1)
  let f := fun z : ℂ => log ‖1 + a * z‖
  have ha : ‖a‖ < 1 := by
    unfold a
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.le]
    exact pow_lt_one₀ hq.le hq' (by omega)
  have hh : InnerProductSpace.HarmonicOnNhd f (Metric.closedBall 0 |(1 : ℝ)|) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    apply AnalyticAt.harmonicAt_log_norm (f := fun z => 1 + a * z) (by fun_prop)
    apply norm_pos_iff.mp
    refine lt_of_lt_of_le ?_ (one_add_norm_lower _)
    rw [norm_mul]
    exact sub_pos.mpr ((mul_le_of_le_one_right (norm_nonneg a) hz').trans_lt ha)
  have hzero := hh.circleAverage_eq (R := 1)
  rw [circleAverage_eq_integral_add (-π), intervalIntegral.integral_comp_add_right
    (fun t => f (circleMap 0 1 t)), zero_add, show 2 * π + -π = π by ring,
    smul_eq_mul, show f 0 = 0 by simp [f]] at hzero
  have h := (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero two_pi_pos.ne')
  simp only [f, a, circleMap, zero_add, Complex.ofReal_one, one_mul] at h
  unfold circleTerm
  rw [intervalIntegral.integral_const_mul, h, mul_zero]

theorem circleTerm_tsum_integral (hq : 0 < q) (hq' : q < 1) :
    (∫ x in -π..π, ∑' n, circleTerm q n x) = 0 := by
  have hi (n : ℕ) : IntegrableOn (circleTerm q n) (Ioc (-π) π) :=
    (circleTerm_continuous hq hq' n).integrableOn_Ioc
  have hs : Summable (fun n => ∫ x in Ioc (-π) π, ‖circleTerm q n x‖) := by
    refine (((summable_geometric_of_lt_one hq.le hq').mul_left (2 / (1 - q))).mul_right
      (volume.real (Ioc (-π) π))).of_norm_bounded ?_
    intro n
    apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    intro x _
    rw [norm_norm]
    exact circleTerm_bound hq hq' n x
  have hu (n : ℕ) : ∫ x in Ioc (-π) π, circleTerm q n x = 0 := by
    rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
      circleTerm_integral hq hq']
  rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    ← integral_tsum_of_summable_integral_norm hi hs]
  simp only [hu, tsum_zero]

section Jacobi

variable {l v ρ : ℝ}

private theorem theta_nome_lt_one (hl : 0 < l) (hv : 0 < v) :
    exp (-(π ^ 2) / (4 * l * v ^ 2)) < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity))
    (by positivity))

/-- Logarithm of the Fourier product in the first half of (37). -/
theorem log_theta_eq_fourier (hl : 0 < l) (hv : 0 < v) (s : ℝ) :
    log (theta l v s) =
      1 / 2 * log (π / (4 * l * v ^ 2)) - lambert (π ^ 2 / (2 * l * v ^ 2)) +
      ∑' n, circleTerm (exp (-(π ^ 2) / (4 * l * v ^ 2))) n (π * s / v) := by
  have hp := jacobi_circle _ (exp_pos _) (theta_nome_lt_one hl hv) _
    (Complex.norm_exp_ofReal_mul_I (π * s / v))
  have ht := theta_pos hl hv s
  have ha : 0 < π / (4 * l * v ^ 2) := by positivity
  rw [theta_fourier hl hv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    log_mul (by positivity) ht.ne', log_div one_ne_zero (by positivity), log_one,
    log_sqrt ha.le, log_exp, show -2 * (-(π ^ 2) / (4 * l * v ^ 2)) =
      π ^ 2 / (2 * l * v ^ 2) by ring] at hp
  simp only [circleTerm]
  linarith only [hp]

/-- Monotonicity of the periodized Gaussian on half a period (Lemma 5). -/
theorem theta_antitoneOn (hl : 0 < l) (hv : 0 < v) :
    AntitoneOn (theta l v) (Icc 0 v) := by
  intro x hx y hy hxy
  have hangle (t : ℝ) (ht : t ∈ Icc 0 v) : π * t / v ∈ Icc 0 π :=
    ⟨div_nonneg (mul_nonneg pi_pos.le ht.1) hv.le,
      (div_le_iff₀ hv).mpr (mul_le_mul_of_nonneg_left ht.2 pi_pos.le)⟩
  rw [← Real.log_le_log_iff (theta_pos hl hv _) (theta_pos hl hv _),
    log_theta_eq_fourier hl hv, log_theta_eq_fourier hl hv]
  exact add_le_add_right (circleTerm_tsum_antitone (exp_pos _) (theta_nome_lt_one hl hv)
    (hangle x hx) (hangle y hy) (by gcongr)) _

/-- The Fourier representation of `J` in the first equality of (37). -/
theorem uniformJ_eq_gaussianTerm_sub_lambert (hρ : 0 < ρ) :
    uniformJ ρ = gaussianTerm ρ - lambert (π ^ 2 / (2 * ρ)) := by
  let q := exp (-(π ^ 2) / (4 * ρ))
  let f := fun x => ∑' n, circleTerm q n x
  have hq : 0 < q := exp_pos _
  have hq' : q < 1 := by simpa [q] using theta_nome_lt_one hρ zero_lt_one
  have hc : Continuous f := circleTerm_tsum_continuous hq hq'
  have hi : (∫ s in (-1 : ℝ)..1, f (π * s)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left f pi_ne_zero, mul_neg, mul_one,
      show (∫ x in -π..π, f x) = 0 from circleTerm_tsum_integral hq hq', smul_zero]
  have he (s : ℝ) : log (theta ρ 1 s) =
      1 / 2 * log (π / (4 * ρ)) - lambert (π ^ 2 / (2 * ρ)) + f (π * s) := by
    simpa only [one_pow, mul_one, div_one] using
      log_theta_eq_fourier hρ zero_lt_one s
  simp only [uniformJ, gaussianTerm, he]
  have hc' : Continuous (fun s => f (π * s)) := hc.comp (continuous_const.mul continuous_id')
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc'.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, hi]
  ring

/-- The positive residue loss and its upper bound (36). -/
theorem uniformJ_loss_le_sinh (hρ : 0 < ρ) :
    0 < gaussianTerm ρ - uniformJ ρ ∧
      gaussianTerm ρ - uniformJ ρ ≤ 1 / (4 * sinh (π ^ 2 / (4 * ρ)) ^ 2) := by
  have hx : 0 < π ^ 2 / (2 * ρ) := by positivity
  rw [uniformJ_eq_gaussianTerm_sub_lambert hρ, sub_sub_cancel,
    show π ^ 2 / (4 * ρ) = π ^ 2 / (2 * ρ) / 2 by ring]
  exact ⟨lambert_pos hx, lambert_le_sinh hx⟩

end Jacobi
end UnifBest
