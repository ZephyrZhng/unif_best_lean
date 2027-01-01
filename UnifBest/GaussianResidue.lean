module

public import UnifBest.Residue
public import UnifBest.Split

/-!
# Strict positivity of the Gaussian residue loss

At frequency `π / v` reduction modulo `2 * v` preserves the characteristic
function. A shift by `v` changes its sign, while the reduced uniform law
is unchanged by every shift. Gaussian characteristic functions never vanish.
-/

public section

open MeasureTheory Set InformationTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace UnifBest

variable {v l : ℝ}

theorem charFun_residue (hv : 0 < v) (μ : Measure ℝ) :
    charFun (μ.map (residue v)) (π / v) = charFun μ (π / v) := by
  rw [charFun_apply_real, charFun_apply_real, integral_map (measurable_residue v).aemeasurable
    (by fun_prop)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  obtain ⟨k, hk⟩ := ((residue_eq_iff hv).mp (rfl : residue v y = residue v y)).2
  have he : π / v * y = π / v * residue v y + k * (2 * π) := by
    calc
      _ = π / v * (residue v y + k * (2 * v)) := congrArg (π / v * ·) hk
      _ = _ := by field_simp
  have hc := congrArg (fun x : ℝ => (x : ℂ)) he
  push_cast at hc
  simp only [Complex.ofReal_div] at hc ⊢
  rw [hc, add_mul, mul_assoc (k : ℂ), Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]

theorem charFun_uniformLaw (hv : 0 < v) : charFun (uniformLaw v) (π / v) = 0 := by
  let := uniformLaw_probability hv
  have hshift : outputLaw (Measure.dirac v) (uniformLaw v) =
      (uniformLaw v).map (fun x => v + x) := by
    unfold outputLaw Measure.snd jointLaw
    rw [Measure.dirac_prod, Measure.map_map measurable_snd (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have he := charFun_residue hv (outputLaw (Measure.dirac v) (uniformLaw v))
  rw [outputLaw_residue hv, hshift, charFun_map_const_add, Real.inner_apply, mul_div_cancel₀ _ hv.ne',
    Complex.exp_pi_mul_I, mul_neg_one] at he
  exact (mul_eq_zero.mp (show (2 : ℂ) * charFun (uniformLaw v) (π / v) = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact he)).resolve_left two_ne_zero

/-- The output characteristic function vanishes at the first frequency
for every input law. -/
theorem charFun_uniform_output (hv : 0 < v) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    charFun (outputLaw μ (uniformLaw v)) (π / v) = 0 := by
  rw [← charFun_residue hv, outputLaw_residue hv, charFun_uniformLaw hv]

theorem gaussian_residue_ne_uniform (hv : 0 < v) (m : ℝ) (s : ℝ≥0) :
    (gaussianReal m s).map (residue v) ≠ uniformLaw v := by
  intro he
  have h := charFun_residue hv (gaussianReal m s)
  rw [he, charFun_uniformLaw hv, charFun_gaussianReal] at h
  exact Complex.exp_ne_zero _ h.symm

/-- The right side of (9) is strictly positive. -/
theorem gaussian_residue_loss_pos (hv : 0 < v) (l : ℝ) :
    0 < klDiv (uniformLaw v) ((gaussianReference l).map (residue v)) := by
  let := uniformLaw_probability hv
  apply pos_iff_ne_zero.mpr
  rw [Ne, klDiv_eq_zero_iff]
  exact (gaussian_residue_ne_uniform hv 0 (Real.toNNReal (1 / (2 * l)))).symm

theorem gaussian_residue_loss_lt_top (hl : 0 < l) (hv : 0 < v) :
    klDiv (uniformLaw v) ((gaussianReference l).map (residue v)) < ⊤ :=
  (residue_loss hv (Measure.dirac 0) (gaussianReference l)).trans_lt
    (uniform_output_klDiv_lt_top hl hv (admissible_zero le_rfl).finitePower)

theorem gaussian_residue_loss_le_outputLoss (hl : 0 < l) (hv : 0 < v) :
    (klDiv (uniformLaw v) ((gaussianReference l).map (residue v))).toReal ≤
      outputLoss l (uniformLaw v) := by
  refine le_outputLoss fun μ _ hi => ?_
  exact ENNReal.toReal_mono (uniform_output_klDiv_lt_top hl hv hi).ne
    (residue_loss hv μ (gaussianReference l))

theorem uniform_outputLoss_pos (hl : 0 < l) (hv : 0 < v) :
    0 < outputLoss l (uniformLaw v) :=
  (ENNReal.toReal_pos (gaussian_residue_loss_pos hv l).ne'
    (gaussian_residue_loss_lt_top hl hv).ne).trans_le
      (gaussian_residue_loss_le_outputLoss hl hv)

theorem uniform_penalizedCapacity_lt_gaussianTerm (hl : 0 < l) (hv : 0 < v) :
    penalizedCapacity l (uniformLaw v) < gaussianTerm (l * v ^ 2) := by
  rw [uniform_penalizedCapacity_split hl hv]
  exact sub_lt_self _ (uniform_outputLoss_pos hl hv)

/-- For every finite positive power the uniform channel falls strictly short
of the first bound in (3). The loss is uniform over all admissible inputs,
so attainment of the supremum is not needed here. -/
theorem uniform_capacity_lt_gaussian {u : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (capacity u (uniformLaw v)).toReal <
      (1 / 2) * log (2 * π * exp 1 * (u + v ^ 2 / 3)) - log (2 * v) := by
  let l := 1 / (2 * (u + v ^ 2 / 3))
  have hl : 0 < l := by unfold l; positivity
  have hupper := (uniformDensity_isNoise hv).capacity_le_penalizedCapacity hl u
  have hbd := (uniformDensity_isNoise hv).penalizedValues_bddAbove hl
  rw [law_uniformDensity] at hupper hbd
  have hzero := le_penalizedCapacity (admissible_zero hu.le).finitePower hbd
  have hnn : 0 ≤ l * u + penalizedCapacity l (uniformLaw v) := by
    simp at hzero
    exact add_nonneg (mul_nonneg hl.le hu.le) (ENNReal.toReal_nonneg.trans hzero)
  refine (ENNReal.toReal_le_of_le_ofReal hnn hupper).trans_lt ?_
  refine (add_lt_add_right (uniform_penalizedCapacity_lt_gaussianTerm hl hv) (l * u)).trans_eq ?_
  have hlin : l * u + l * v ^ 2 / 3 = 1 / 2 := by unfold l; field_simp
  have he : π / (4 * (l * v ^ 2)) = (2 * π * exp 1 * (u + v ^ 2 / 3)) / exp 1 / (2 * v) ^ 2 := by
    unfold l
    field_simp
    ring
  rw [gaussianTerm, he, log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_pow, log_exp]
  push_cast
  linarith only [hlin]

end UnifBest
