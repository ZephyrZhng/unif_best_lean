module

public import UnifBest.Theta
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The second derivative of the uniform loss

The lattice sum is a moment-generating function on the whole real line,
so its logarithm is smooth. Convexity gives the sign. The quadratic part
accounts for the entire increase of the first derivative over one period.
-/

public section

open Real MeasureTheory ProbabilityTheory Set

namespace UnifBest

variable {l : ℝ}

/-- The second derivative in the paired Taylor remainders of Lemma 9. -/
@[expose] noncomputable def curvature (l : ℝ) : ℝ → ℝ := deriv (deriv (uniformLoss l 1))

/-- The lattice expansion in (11) realizes the loss as the cumulant
generating function of a finite discrete measure. -/
theorem loss_analytic (hl : 0 < l) (x : ℝ) : AnalyticAt ℝ (uniformLoss l 1) x := by
  let X (k : ℤ) := -4 * l * (k : ℝ)
  let w (k : ℤ) := ENNReal.ofReal (exp (latticeScore l 1 k 0))
  let μ := Measure.count.withDensity w
  have hm : Measurable w := measurable_of_countable _
  have hf : ∀ᵐ k ∂Measure.count, w k < ⊤ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have he (k : ℤ) (y : ℝ) :
      (w k).toReal • exp (y * X k) = exp (latticeScore l 1 k y) := by
    rw [smul_eq_mul, show (w k).toReal = exp (latticeScore l 1 k 0) from
      ENNReal.toReal_ofReal (exp_pos _).le, ← exp_add]
    unfold X latticeScore
    congr 1
    ring
  have hi (y : ℝ) :
      Integrable (fun k => exp (latticeScore l 1 k y)) Measure.count :=
    integrable_count_iff.mpr (latticeScore_hasSum hl one_pos y).summable.norm
  have hs : integrableExpSet X μ = univ := by
    apply eq_univ_of_forall
    intro y
    change Integrable (fun k => exp (y * X k)) (Measure.count.withDensity w)
    rw [integrable_withDensity_iff_integrable_smul' hm hf]
    simp only [he]
    exact hi y
  have hc : uniformLoss l 1 = cgf X μ := by
    funext y
    unfold cgf mgf μ
    rw [integral_withDensity_eq_integral_toReal_smul hm hf]
    simp only [he]
    rw [integral_countable (hi y)]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      (latticeScore_hasSum hl one_pos y).tsum_eq, log_exp]
  rw [hc]
  exact analyticAt_cgf (by rw [hs, interior_univ]; exact mem_univ x)

theorem loss_contDiff (hl : 0 < l) : ContDiff ℝ 2 (uniformLoss l 1) :=
  contDiff_iff_contDiffAt.mpr fun y => (loss_analytic hl y).contDiffAt

theorem loss_deriv_contDiff (hl : 0 < l) : ContDiff ℝ 1 (deriv (uniformLoss l 1)) :=
  (loss_contDiff hl).deriv'

theorem curvature_continuous (hl : 0 < l) : Continuous (curvature l) :=
  ((loss_deriv_contDiff hl).deriv' (n := 0)).continuous

theorem curvature_nonneg (hl : 0 < l) (y : ℝ) : 0 ≤ curvature l y := by
  have hd := (loss_contDiff hl).differentiable (by norm_num)
  have hm : Monotone (deriv (uniformLoss l 1)) :=
    monotoneOn_univ.mp ((uniformLoss_convex hl one_pos).monotoneOn_deriv (fun x _ => hd x))
  exact hm.deriv_nonneg

/-- The logarithm of theta contributes no net change over a period. -/
theorem loss_deriv_shift (hl : 0 < l) (y : ℝ) :
    deriv (uniformLoss l 1) (y + 2) = deriv (uniformLoss l 1) y + 4 * l := by
  have hp : Function.Periodic (theta l 1) 2 := by
    simpa only [mul_one] using theta_periodic hl one_pos
  have he : (fun z => uniformLoss l 1 (z + 2)) =
      (fun z => uniformLoss l 1 z + 4 * l * (z + 1)) := by
    funext z
    rw [uniformLoss, uniformLoss, hp z]
    ring
  have hd := ((loss_contDiff hl).differentiable (by norm_num) y).hasDerivAt
  have ha := hd.fun_add (((hasDerivAt_id' y).add_const 1).const_mul (4 * l))
  rw [← deriv_comp_add_const, he, ha.deriv, mul_one]

theorem curvature_periodic (hl : 0 < l) : Function.Periodic (curvature l) 2 := by
  intro y
  have he := funext (loss_deriv_shift hl)
  rw [curvature, ← deriv_comp_add_const, he, deriv_add_const]

theorem curvature_interval (hl : 0 < l) (x a b : ℝ) :
    (∫ z in a..b, curvature l (x + z)) =
      deriv (uniformLoss l 1) (x + b) - deriv (uniformLoss l 1) (x + a) := by
  rw [intervalIntegral.integral_comp_add_left (curvature l) x]
  exact intervalIntegral.integral_deriv_eq_sub' (deriv (uniformLoss l 1)) rfl
    (fun y _ => (loss_deriv_contDiff hl).differentiable one_ne_zero y)
    (curvature_continuous hl).continuousOn

theorem curvature_integral (hl : 0 < l) (x : ℝ) :
    (∫ z in (-1 : ℝ)..1, curvature l (x + z)) = 4 * l := by
  rw [curvature_interval hl, show x + 1 = x + -1 + 2 by ring, loss_deriv_shift hl,
    add_sub_cancel_left]

/-- Integral identity in (48), with signed displacement `d` covering both
directions. The interval integral on the right changes sign for `-d`. -/
theorem curvature_pair (hl : 0 < l) (x d : ℝ) :
    (∫ z in -(1 + d)..(1 + d), curvature l (x + z)) =
      4 * l + ∫ z in -d..d, curvature l (x + 1 + z) := by
  rw [curvature_interval hl, curvature_interval hl, ← add_assoc,
    show x + 1 + -d = x + -(1 + d) + 2 by ring, loss_deriv_shift hl]
  ring

end UnifBest
