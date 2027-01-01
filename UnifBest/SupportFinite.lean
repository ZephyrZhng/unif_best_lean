module

public import UnifBest.Width
public import UnifBest.SupportPotential
public import UnifBest.ShiftCertificate
import UnifBest.CompactNoise
import UnifBest.ResidueTilt
import UnifBest.TiltCost

/-!
# Proposition 6 on a bounded interval

We use a dual proof of (39). On the residue interval tilt the noise weight
by `exp (B + H)`, where `B` integrates the excess derivative in (39).
Choose `H` so that the tilted weight still decreases, the log test
potential increases, and both `H` and `L - H` increase. These four order
properties replace rearrangement of the output density.

A shift increases the expected log test potential. Thus the symbol at
zero gives the largest cost. Chebyshev's integral inequality bounds the
contributions of `H` under the tilted law and `L - H` under the original
law by their respective uniform averages. Hoeffding's lemma bounds the
remaining cost of `B` by its squared range divided by eight.
-/

public section
open MeasureTheory Real Set

namespace UnifBest

variable {f w D V B H R : ℝ → ℝ} {c l A : ℝ}

private theorem radial_uniform_integrable (hc : 0 < c) (hD : ContinuousOn D (Icc 0 c)) :
    Integrable (fun z => D |z|) (uniformLaw c) := by
  rw [← law_uniformDensity]
  exact compact_radial_integrable (uniformDensity_isNoise hc).boundedNoise
    (w := fun _ => 1 / (2 * c)) (fun _ => rfl) hD

private theorem radial_uniform_bound (hc : 0 < c) (h : BoundedNoise f)
    (hw : ContinuousOn w (Icc 0 c)) (hw' : AntitoneOn w (Icc 0 c))
    (hf : ∀ z, f z = if |z| ≤ c then w |z| else 0)
    (hD : ContinuousOn D (Icc 0 c)) (hm : MonotoneOn D (Icc 0 c)) :
    (∫ z, D |z| ∂law f) ≤ ∫ z, D |z| ∂uniformLaw c := by
  have := h.probability
  have hw₁ : (∫ z in Ico (-c) c, w |z|) = 1 := by
    simpa using (compact_integral h hf (fun _ => 1)).symm
  rw [compact_integral h hf]
  simpa only [hw₁, one_mul] using shift_order_uniform hc hw hw' hD hm

private theorem radial_shift_bound (hc : 0 < c) (h : BoundedNoise f)
    (hw : ContinuousOn w (Icc 0 c)) (hw' : AntitoneOn w (Icc 0 c))
    (hf : ∀ z, f z = if |z| ≤ c then w |z| else 0)
    (hD : ContinuousOn D (Icc 0 c)) (hm : MonotoneOn D (Icc 0 c)) (x : ℝ) :
    (∫ z, D |residue c z| ∂law f) ≤ ∫ z, D |residue c (x + z)| ∂law f := by
  have he : (∫ z, D |residue c z| ∂law f) = ∫ z, D |z| ∂law f := by
    apply integral_congr_ae
    filter_upwards [compact_ae h hf] with z hz
    rw [residue_eq_self hc hz]
  rw [he, compact_integral h hf, compact_integral h hf]
  exact shift_order hc hw hw' hD hm x

private theorem tilt_normalization (hc : 0 < c) (h : BoundedNoise f)
    (hf : ∀ z, f z = if |z| ≤ c then w |z| else 0)
    (hB : ContinuousOn B (Icc 0 c)) (hH : ContinuousOn H (Icc 0 c))
    (h0 : B 0 = 0) (hmB : MonotoneOn B (Icc 0 c)) (hmH : MonotoneOn H (Icc 0 c))
    (hR : ContinuousOn R (Icc 0 c)) (hmR : AntitoneOn R (Icc 0 c))
    (hr : ∀ t, R t = w t * exp (B t + H t)) :
    log (∫ z in Ico (-c) c, R |z|) ≤
      (∫ z, B |z| ∂law f) + B c ^ 2 / 8 + (∫ z, H |z| ∂uniformLaw c) := by
  have := h.probability
  have he : (∫ z, exp (B |z| + H |z|) ∂law f) = ∫ z in Ico (-c) c, R |z| := by
    rw [compact_integral h hf]
    simp only [hr]
  have hm : (∫ z, exp (B |z| + H |z|) * H |z| ∂law f) ≤
      (∫ z, exp (B |z| + H |z|) ∂law f) * (∫ z, H |z| ∂uniformLaw c) := by
    rw [he, compact_integral h hf]
    simpa only [hr, mul_assoc] using shift_order_uniform hc hR hmR hH hmH
  have ha : ∀ᵐ z ∂law f, |z| ∈ Icc 0 c :=
    (compact_ae h hf).mono fun z hz => ⟨abs_nonneg _, abs_le.mpr (mem_Icc_of_Ico hz)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  rw [← he]
  refine (tilt_cost (M := B c) (C := C)
    (compact_radial_integrable h hf hB).aemeasurable
    (compact_radial_integrable h hf hH).aemeasurable ?_ ?_ hm).2
  · filter_upwards [ha] with z hz
    exact ⟨h0 ▸ hmB (left_mem_Icc.mpr hc.le) hz hz.1, hmB hz (right_mem_Icc.mpr hc.le) hz.2⟩
  · filter_upwards [ha] with z hz
    exact hC _ hz

private theorem finite_test_cost (hl : 0 < l) (hc : 0 < c) (h : BoundedNoise f)
    (hw : ContinuousOn w (Icc 0 c)) (hw' : AntitoneOn w (Icc 0 c))
    (hw₀ : ∀ t ∈ Icc 0 c, 0 < w t)
    (hf : ∀ z, f z = if |z| ≤ c then w |z| else 0)
    (hB : ContinuousOn B (Icc 0 c)) (hH : ContinuousOn H (Icc 0 c))
    (h0 : B 0 = 0) (hmB : MonotoneOn B (Icc 0 c)) (hmH : MonotoneOn H (Icc 0 c))
    (hmL : MonotoneOn (fun t => uniformLoss l c t - H t) (Icc 0 c))
    (hR : ContinuousOn R (Icc 0 c)) (hmR : AntitoneOn R (Icc 0 c))
    (hr : ∀ t, R t = w t * exp (B t + H t)) :
    (∫ z, log (f z) - log (residueTilt l c R z) ∂law f) + log (∫ z, residueTilt l c R z) ≤
      uniformJ (l * c ^ 2) + B c ^ 2 / 8 := by
  have hpos (t) (ht : t ∈ Icc 0 c) : 0 < R t := by rw [hr]; exact mul_pos (hw₀ _ ht) (exp_pos _)
  obtain ⟨_, _, _, hZ, hlog⟩ := residueTilt_spec hl hc hR hpos
  have hi : (∫ z, log (f z) - log (residueTilt l c R z) ∂law f) =
      ∫ z, (uniformLoss l c |z| - H |z|) - B |z| ∂law f := by
    apply integral_congr_ae
    filter_upwards [compact_ae h hf] with z hz
    have hz' := abs_le.mpr (mem_Icc_of_Ico hz)
    rw [hf, ite_eq_left hz', hlog, residue_eq_self hc hz, hr,
      log_mul (hw₀ _ ⟨abs_nonneg _, hz'⟩).ne' (exp_pos _).ne', log_exp, uniformLoss, sq_abs]
    ring
  have hL := (uniformLoss_continuous hl hc).continuousOn (s := Icc 0 c)
  have hLH : ContinuousOn (fun t => uniformLoss l c t - H t) (Icc 0 c) := hL.sub hH
  have hbound := radial_uniform_bound hc h hw hw' hf hLH hmL
  rw [integral_sub (radial_uniform_integrable hc hL) (radial_uniform_integrable hc hH),
    uniformLoss_abs_expectation hl hc] at hbound
  rw [hi, hZ, integral_sub (compact_radial_integrable h hf hLH)
    (compact_radial_integrable h hf hB)]
  linarith only [hbound, tilt_normalization hc h hf hB hH h0 hmB hmH hR hmR hr]

/-- Proposition 6 for bounded support. The density is specified in
normalized form on the closed interval, with an arbitrary positive
proportionality constant. Its values at the endpoints do not affect the law. -/
theorem support_finite (hl : 0 < l) (hc : 0 < c) (hA : 0 < A)
    (hV : AbsolutelyContinuousOnInterval V 0 c) (hm : MonotoneOn V (Icc 0 c))
    (hf : ∀ z : ℝ, f z = if |z| ≤ c then A * exp (-V |z|) else 0)
    (hp : IsProbabilityMeasure (law f)) :
    penalizedCapacity l (law f) ≤ uniformJ (l * c ^ 2) +
      (∫ z in Ioc 0 c, max (deriv V z - 2 * l * z) 0) ^ 2 / 8 := by
  let w := fun t => A * exp (-V t)
  let K := fun t => log (theta l c t)
  have hcv : ContinuousOn V (Icc 0 c) := by simpa [uIcc_of_le hc.le] using hV.continuousOn
  have hw : ContinuousOn w (Icc 0 c) := continuousOn_const.mul hcv.neg.rexp
  have hw' : AntitoneOn w (Icc 0 c) := fun _ hx _ hy hxy =>
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (hm hx hy hxy))) hA.le
  have hw₀ (t) (_ : t ∈ Icc 0 c) : 0 < w t := mul_pos hA (exp_pos _)
  have h := compact_noise hc hw hw' hw₀ hf hp
  have hK : AntitoneOn K (Icc 0 c) := fun _ hx _ hy hxy =>
    log_le_log (theta_pos hl hc _) (theta_antitoneOn hl hc hx hy hxy)
  have hL : MonotoneOn (fun x => l*x^2 + K x) (Icc 0 c) :=
    (uniformLoss_mono hl hc).mono Icc_subset_Ici_self
  obtain ⟨B, H, hB, hH, h0, harea, hmB, hmD, hmH, hmL, hmR⟩ :=
    exists_support_potentials hc hl hV hm hK hL
  let R := fun t => w t * exp (B t + H t)
  let D := fun t => log (R t) - K t
  have hR : ContinuousOn R (Icc 0 c) := hw.mul (hB.add hH).rexp
  have hpR (t) (ht : t ∈ Icc 0 c) : 0 < R t := mul_pos (hw₀ t ht) (exp_pos _)
  have hD : ContinuousOn D (Icc 0 c) :=
    (hR.log (fun _ ht => (hpR _ ht).ne')).sub
      ((theta_continuous hl hc).log (fun t => (theta_pos hl hc t).ne')).continuousOn
  have hlogR (t : ℝ) : log (R t) = log A - V t + (B t + H t) := by
    rw [show R t = _ from rfl, log_mul (mul_pos hA (exp_pos _)).ne' (exp_pos _).ne',
      log_mul hA.ne' (exp_pos _).ne', log_exp, log_exp, sub_eq_add_neg]
  have hdec : AntitoneOn R (Icc 0 c) := by
    intro x hx y hy hxy
    rw [← log_le_log_iff (hpR _ hy) (hpR _ hx), hlogR, hlogR]
    linarith only [hmR hx hy hxy]
  have hinc : MonotoneOn D (Icc 0 c) := by
    intro x hx y hy hxy
    dsimp only [D]
    rw [hlogR, hlogR]
    linarith only [hmD hx hy hxy]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  obtain ⟨hT, hpos, hi, _, hlog⟩ := residueTilt_spec hl hc hR hpR
  rw [← harea]
  refine h.shift_certificate (D := fun z => D |residue c z|) (C := C) hT hpos hi hlog ?_
    (radial_shift_bound hc h hw hw' hf hD hinc)
    (finite_test_cost hl hc h hw hw' hw₀ hf hB hH h0 hmB hmH hmL hR hdec (fun _ => rfl))
  intro y
  have hu : |D (|residue c y|)| ≤ C := hC _ (abs_residue_mem hc y)
  exact hu.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hu) (le_add_of_nonneg_right (sq_nonneg _)))

end UnifBest
