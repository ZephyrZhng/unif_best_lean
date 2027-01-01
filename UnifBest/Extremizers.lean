module

public import UnifBest.Examples

/-!
# Admissibility and sharpness examples

The symmetric uniform representative and the centered Laplace density have
the stated second moments, satisfy the hypotheses of both theorems, and
attain equality in the moment interpolation at every order.
-/

public section

open Real MeasureTheory Set

namespace UnifBest

variable {v m : ℝ}

/-- The symmetric version of the uniform density, including both endpoints. -/
@[expose] noncomputable def uniformDensity (m z : ℝ) : ℝ :=
  if |z| ≤ m then 1 / (2 * m) else 0

@[expose] noncomputable def laplaceDensity (m z : ℝ) : ℝ :=
  exp (-|z| / m) / (2 * m)

theorem law_uniformDensity (m : ℝ) : law (uniformDensity m) = uniformLaw m :=
  (uniformLaw_eq_symmetric m).symm

theorem law_laplaceDensity (m : ℝ) : law (laplaceDensity m) = laplaceLaw m := rfl

theorem uniformLaw_probability (hm : 0 < m) : IsProbabilityMeasure (uniformLaw m) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa [integral_const] using integral_uniformLaw_abs_pow hm 0

theorem laplaceLaw_probability (hm : 0 < m) : IsProbabilityMeasure (laplaceLaw m) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa [integral_const] using integral_laplaceLaw_abs_pow hm 0

private theorem power_integrable {μ : Measure ℝ} (hv : 0 < v)
    (h₂ : (∫ z : ℝ, z ^ 2 ∂μ) = v ^ 2 / 3) : Integrable (fun z : ℝ => z ^ 2) μ := by
  by_contra h
  rw [integral_undef h] at h₂
  exact (show 0 < v ^ 2 / 3 by positivity).ne h₂

theorem uniformDensity_isNoise (hm : 0 < m) : IsNoise m (uniformDensity m) := by
  have h₂ : (∫ z : ℝ, z ^ 2 ∂law (uniformDensity m)) = m ^ 2 / 3 := by
    rw [law_uniformDensity]
    have h := integral_uniformLaw_abs_pow hm 2
    norm_num [sq_abs] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, power_integrable hm h₂, h₂⟩
  · exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  · intro z
    unfold uniformDensity
    split <;> positivity
  · rw [law_uniformDensity]
    exact uniformLaw_probability hm
  · intro z
    simp [uniformDensity]
  · have hs : {z | 0 < uniformDensity m z} = Icc (-m) m := by
      ext z
      simp only [mem_ofPred_eq, mem_Icc, ← abs_le, uniformDensity]
      by_cases hz : |z| ≤ m
      · simp [hz, hm]
      · simp [hz]
    rw [hs]
    refine (concaveOn_const (log (1 / (2 * m))) (convex_Icc _ _)).congr ?_
    intro z hz
    simp [uniformDensity, abs_le.mpr hz]

theorem laplaceDensity_isNoise_of_eq (hv : 0 < v) (hm : 0 < m) (hvm : v ^ 2 = 6 * m ^ 2) :
    IsNoise v (laplaceDensity m) := by
  have h₂ : (∫ z : ℝ, z ^ 2 ∂law (laplaceDensity m)) = v ^ 2 / 3 := by
    rw [law_laplaceDensity, hvm]
    have h := integral_laplaceLaw_abs_pow hm 2
    norm_num [sq_abs, Nat.factorial] at h
    linarith only [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, power_integrable hv h₂, h₂⟩
  · unfold laplaceDensity
    fun_prop
  · intro z
    unfold laplaceDensity
    positivity
  · exact laplaceLaw_probability hm
  · intro z
    simp [laplaceDensity]
  · have hs : {z | 0 < laplaceDensity m z} = univ := by
      apply eq_univ_of_forall
      intro z
      change 0 < exp (-|z| / m) / (2 * m)
      positivity
    rw [hs]
    have hc := (convexOn_norm (E := ℝ) convex_univ).neg.smul (inv_pos.mpr hm).le
    refine (hc.sub (convexOn_const (log (2 * m)) convex_univ)).congr ?_
    intro z _
    simp only [laplaceDensity, log_div (exp_pos _).ne' (by positivity : 2 * m ≠ 0),
      log_exp, Pi.sub_apply, Pi.neg_apply, norm_eq_abs, smul_eq_mul]
    rw [div_eq_inv_mul]

theorem laplaceDensity_isNoise (hv : 0 < v) : IsNoise v (laplaceDensity (v / √6)) := by
  apply laplaceDensity_isNoise_of_eq hv (by positivity)
  rw [div_pow, sq_sqrt (by norm_num)]
  ring

theorem laplaceDensity_isNoise_scale (hm : 0 < m) : IsNoise (√6 * m) (laplaceDensity m) :=
  laplaceDensity_isNoise_of_eq (v := √6 * m) (by positivity) hm
    (by rw [mul_pow, sq_sqrt (by norm_num)])

theorem scale_uniformDensity (hm : 0 < m) : scale (uniformDensity m) = m := by
  rw [(uniformDensity_isNoise hm).scale_eq]
  simp only [uniformDensity, abs_zero, ite_eq_left hm.le]
  field_simp

theorem scale_laplaceDensity (hm : 0 < m) : scale (laplaceDensity m) = m := by
  have h := laplaceDensity_isNoise_scale hm
  rw [h.scale_eq]
  simp only [laplaceDensity, abs_zero, neg_zero, zero_div, exp_zero]
  field_simp

theorem uniformDensity_moment (hm : 0 < m) (k : ℕ) :
    absMoment (uniformDensity m) k = interpolatedMoment (uniformDensity m) k := by
  apply (uniformDensity_isNoise hm).absMoment_eq_of_extremizer
  exact Or.inl (by rw [law_uniformDensity, scale_uniformDensity hm])

theorem laplaceDensity_moment (hm : 0 < m) (k : ℕ) :
    absMoment (laplaceDensity m) k = interpolatedMoment (laplaceDensity m) k := by
  have h := laplaceDensity_isNoise_scale hm
  apply h.absMoment_eq_of_extremizer
  exact Or.inr (by rw [law_laplaceDensity, scale_laplaceDensity hm])

theorem laplaceDensity_entropy_gap (hm : 0 < m) :
    entropy (laplaceDensity m) - minEntropy (laplaceDensity m) = 1 := by
  have h := laplaceDensity_isNoise_scale hm
  rw [h.entropy_of_laplaceLaw hm (law_laplaceDensity m), minEntropy_eq_log_two_mul_scale,
    scale_laplaceDensity hm]
  ring

/-- Any coefficient valid in (7) for every noise density at one fixed
positive variance is bounded above by the coefficient in the paper. -/
theorem sharp_entropy_optimal (hv : 0 < v) {c : ℝ} (hc : ∀ g : ℝ → ℝ, IsNoise v g →
    c * (entropy g - minEntropy g) ≤ entropy g - log (2 * v)) : c ≤ 1 - log 6 / 2 := by
  have hm : 0 < v / √6 := by positivity
  have h := laplaceDensity_isNoise hv
  have he := (h.secondMoment_eq_iff hv).mp (laplaceDensity_moment hm 2)
  have hb := hc _ h
  rw [← he, laplaceDensity_entropy_gap hm, mul_one, mul_one] at hb
  exact hb

/-- With equal second moments the two laws differ already at the
first absolute moment. -/
theorem laplaceLaw_ne_uniformLaw (hv : 0 < v) : laplaceLaw (v / √6) ≠ uniformLaw v := by
  intro he
  have h := integral_laplaceLaw_abs_pow (show 0 < v / √6 by positivity) 1
  rw [he, integral_uniformLaw_abs_pow hv] at h
  norm_num at h
  have hs : 0 < √6 := by positivity
  field_simp at h
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]

/-- Specializing the capacity theorem to the Laplace competitor requires
its admissibility and the strict distinction of the two laws. -/
theorem laplace_capacity_lt_of_capacityStatement (h : CapacityStatement) {u : ℝ}
    (hu : 0 < u) (hv : 0 < v) : capacity u (laplaceLaw (v / √6)) < capacity u (uniformLaw v) := by
  obtain ⟨hle, heq⟩ := h u v hu hv _ (laplaceDensity_isNoise hv)
  exact hle.lt_of_ne fun he => laplaceLaw_ne_uniformLaw hv (heq.mp he)

end UnifBest
