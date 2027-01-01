module

public import UnifBest.Residue

/-!
# Symmetric decreasing weights and shifted monotone tests

A reflection exchanges the distances to two fixed points on either the
line or the circle. Integrate the two-point rearrangement inequality over
these pairs to compare shifts. Integrating the same inequality over all
pairs gives the comparison with the uniform law.
-/

public section

open MeasureTheory Set

namespace UnifBest

variable {w D : ℝ → ℝ} {s : Set ℝ} {c : ℝ}

private theorem pair_order (hw : AntitoneOn w s) (hD : MonotoneOn D s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    w a * D a + w b * D b ≤ w a * D b + w b * D a := by
  rcases le_total a b with h | h
  · linarith only [mul_nonneg (sub_nonneg.mpr (hw ha hb h)) (sub_nonneg.mpr (hD ha hb h))]
  · linarith only [mul_nonneg (sub_nonneg.mpr (hw hb ha h)) (sub_nonneg.mpr (hD hb ha h))]

/-- The identity in (40) for an arbitrary measure-preserving involution.
Only integrability of the original and reflected products is needed.
Monotonicity enters later, in determining the sign. -/
theorem reflection_identity {μ : Measure ℝ} {T f P : ℝ → ℝ}
    (hT : MeasurePreserving T μ μ) (hinv : ∀ᵐ z ∂μ, T (T z) = z)
    (h₀ : Integrable (fun z => f z * P z) μ)
    (h₁ : Integrable (fun z => f z * P (T z)) μ) :
    (∫ z, f z * P (T z) ∂μ) - (∫ z, f z * P z ∂μ) =
      1 / 2 * ∫ z, (f z - f (T z)) * (P (T z) - P z) ∂μ := by
  have hcomp {F : ℝ → ℝ} (hF : Integrable F μ) :
      (∫ z, (F ∘ T) z ∂μ) = ∫ z, F z ∂μ := by
    have hmeas : AEStronglyMeasurable F (μ.map T) := by
      rw [hT.map_eq]
      exact hF.aestronglyMeasurable
    conv_rhs => rw [← hT.map_eq, integral_map hT.measurable.aemeasurable hmeas]
    rfl
  have h₀' := hT.integrable_comp_of_integrable h₀
  have h₁' := hT.integrable_comp_of_integrable h₁
  have he : (fun z => (f z - f (T z)) * (P (T z) - P z)) =ᵐ[μ]
      (fun z => f z * P (T z) + f (T z) * P (T (T z)) - (f z * P z + f (T z) * P (T z))) := by
    filter_upwards [hinv] with z hz
    rw [hz]
    ring
  have h := integral_sub (h₁.add h₁') (h₀.add h₀')
  simp only [Pi.add_apply] at h
  rw [integral_add h₁ h₁', integral_add h₀ h₀', hcomp h₁, hcomp h₀] at h
  simp only [Function.comp_apply] at h
  rw [integral_congr_ae he, h]
  ring

private theorem reflection_order {μ : Measure ℝ} {T : ℝ → ℝ}
    (hT : MeasurePreserving T μ μ) (hinv : ∀ᵐ z ∂μ, T (T z) = z)
    (hw : AntitoneOn w s) (hD : MonotoneOn D s)
    (hs : ∀ᵐ z ∂μ, |z| ∈ s ∧ |T z| ∈ s)
    (h₀ : Integrable (fun z => w |z| * D |z|) μ)
    (h₁ : Integrable (fun z => w |z| * D |T z|) μ) :
    (∫ z, w |z| * D |z| ∂μ) ≤ ∫ z, w |z| * D |T z| ∂μ := by
  rw [← sub_nonneg, reflection_identity (f := fun z => w |z|) (P := fun z => D |z|)
    hT hinv h₀ h₁]
  refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
  filter_upwards [hs] with z hz
  change 0 ≤ (w |z| - w |T z|) * (D |T z| - D |z|)
  linarith only [pair_order hw hD hz.1 hz.2]

/-- Absolute centered residue is even, including the ties at odd
multiples of the half-period. -/
theorem abs_residue_neg (hc : 0 < c) (y : ℝ) :
    |residue c (-y)| = |residue c y| := by
  obtain ⟨hy, k, hk⟩ := (residue_eq_iff hc (y := y)).mp rfl
  rcases hy.1.eq_or_lt with h | h
  · have he : residue c (-y) = residue c y := by
      apply (residue_eq_iff hc).mpr
      refine ⟨hy, 1 - k, ?_⟩
      push_cast
      linarith only [hk, h]
    rw [he]
  · have he : residue c (-y) = -residue c y := by
      apply (residue_eq_iff hc).mpr
      refine ⟨⟨neg_le_neg hy.2.le, by linarith only [h]⟩, -k, ?_⟩
      push_cast
      linarith only [hk]
    rw [he, abs_neg]

private theorem residue_reflection_involutive (hc : 0 < c) (x : ℝ) {z : ℝ}
    (hz : z ∈ Ico (-c) c) : residue c (-x - residue c (-x - z)) = z := by
  obtain ⟨_, k, hk⟩ := (residue_eq_iff hc (y := -x - z)).mp rfl
  exact (residue_eq_iff hc).mpr ⟨hz, k, by linarith only [hk]⟩

private theorem residue_reflection_integral (hc : 0 < c) (x : ℝ) (F : ℝ → ℝ) :
    (∫ z in Ico (-c) c, F (residue c (-x - z))) = ∫ z in Ico (-c) c, F z := by
  let g := F ∘ residue c
  have hp := ((residue_periodic hc).comp F).intervalIntegral_add_eq (-x - c) (-c)
  rw [show -x - c + 2 * c = -x - -c by ring, show -c + 2 * c = c by ring] at hp
  have h : (∫ z in Ico (-c) c, g (-x - z)) = ∫ z in Ico (-c) c, g z := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hc.le),
      intervalIntegral.integral_comp_sub_left g, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_self hc.le)]
    exact hp
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
  exact congrArg F (residue_eq_self hc hz)

/-- Reflection about a point on the circle preserves length. -/
theorem residue_reflection_preserving (hc : 0 < c) (x : ℝ) :
    MeasurePreserving (fun z => residue c (-x - z))
      (volume.restrict (Ico (-c) c)) (volume.restrict (Ico (-c) c)) := by
  have hm : Measurable (fun z => residue c (-x - z)) :=
    (measurable_residue c).comp (measurable_const.sub measurable_id')
  refine ⟨hm, ?_⟩
  ext1 A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hmF : Measurable (A.indicator (1 : ℝ → ℝ)) :=
    (measurable_const (a := (1 : ℝ))).indicator hA
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hA,
    ← integral_indicator_one hA, integral_map hm.aemeasurable
      hmF.aestronglyMeasurable]
  exact residue_reflection_integral hc x _

private theorem abs_mem_Icc {z : ℝ} (hz : z ∈ Ico (-c) c) : |z| ∈ Icc 0 c :=
  ⟨abs_nonneg _, abs_le.mpr ⟨hz.1, hz.2.le⟩⟩

theorem abs_residue_mem (hc : 0 < c) (z : ℝ) : |residue c z| ∈ Icc 0 c :=
  abs_mem_Icc (residue_mem hc z)

theorem abs_residue_le_self (hc : 0 < c) (z : ℝ) : |residue c z| ≤ |z| := by
  rcases le_or_gt c |z| with h | h
  · exact (abs_residue_mem hc z).2.trans h
  · rw [residue_eq_self hc ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2⟩]

/-- Distance to zero on the circle varies continuously even across the
cut in the chosen representatives. -/
theorem lipschitz_abs_residue (hc : 0 < c) :
    LipschitzWith 1 (fun z => |residue c z|) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  obtain ⟨_, k, hk⟩ := (residue_eq_iff hc (y := y)).mp rfl
  have he : residue c x = residue c (residue c y + (x - y)) := by
    rw [← (residue_periodic hc).zsmul k (residue c y + (x - y)), zsmul_eq_mul]
    congr 1
    linarith only [hk]
  rw [he]
  exact (abs_residue_le_self hc _).trans (abs_add_le _ _)

theorem continuous_abs_residue_comp (hc : 0 < c) (hD : ContinuousOn D (Icc 0 c)) :
    Continuous (fun z => D |residue c z|) :=
  hD.comp_continuous (lipschitz_abs_residue hc).continuous (abs_residue_mem hc)

private theorem continuousOn_abs {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 c)) :
    ContinuousOn (fun z => F |z|) (Icc (-c) c) :=
  hF.comp' continuous_abs.continuousOn (fun z hz => ⟨abs_nonneg z, abs_le.mpr hz⟩)

theorem integrable_radial_residue_shift (hc : 0 < c) (hw : ContinuousOn w (Icc 0 c))
    (hD : ContinuousOn D (Icc 0 c)) (x : ℝ) :
    IntegrableOn (fun z => w |z| * D |residue c (x + z)|) (Ico (-c) c) := by
  have hd : Continuous (fun z => D |residue c (x + z)|) :=
    (continuous_abs_residue_comp hc hD).comp (continuous_const.add continuous_id')
  exact ((continuousOn_abs hw).mul hd.continuousOn).integrableOn_Icc.mono_set
    Ico_subset_Icc_self

/-- Circular translates can only increase the integral of an increasing
radial test against a decreasing radial weight. -/
theorem shift_order (hc : 0 < c) (hw : ContinuousOn w (Icc 0 c))
    (hw' : AntitoneOn w (Icc 0 c)) (hD : ContinuousOn D (Icc 0 c))
    (hD' : MonotoneOn D (Icc 0 c)) (x : ℝ) :
    (∫ z in Ico (-c) c, w |z| * D |z|) ≤
      ∫ z in Ico (-c) c, w |z| * D |residue c (x + z)| := by
  have hT := residue_reflection_preserving hc x
  have h₀ : IntegrableOn (fun z => w |z| * D |z|) (Ico (-c) c) :=
    ((continuousOn_abs hw).mul (continuousOn_abs hD)).integrableOn_Icc.mono_set
      Ico_subset_Icc_self
  have he (z : ℝ) : |residue c (-x - z)| = |residue c (x + z)| := by
    rw [show -x - z = -(x + z) by ring, abs_residue_neg hc]
  have h₁ : IntegrableOn (fun z => w |z| * D |residue c (-x - z)|) (Ico (-c) c) := by
    simp only [he]
    exact integrable_radial_residue_shift hc hw hD x
  suffices (∫ z in Ico (-c) c, w |z| * D |z|) ≤
      ∫ z in Ico (-c) c, w |z| * D |residue c (-x - z)| by
    simpa only [he] using this
  refine reflection_order hT ?_ hw' hD' ?_ h₀ h₁
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    exact residue_reflection_involutive hc x hz
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    exact ⟨abs_mem_Icc hz, abs_mem_Icc (residue_mem hc _)⟩

private theorem chebyshev_order {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hw : AntitoneOn w s) (hD : MonotoneOn D s) (hs : ∀ᵐ z ∂μ, |z| ∈ s)
    (hiw : Integrable (fun z => w |z|) μ) (hiD : Integrable (fun z => D |z|) μ)
    (hi : Integrable (fun z => w |z| * D |z|) μ) :
    μ.real univ * (∫ z, w |z| * D |z| ∂μ) ≤ (∫ z, w |z| ∂μ) * ∫ z, D |z| ∂μ := by
  have hpair : ∀ᵐ y ∂μ, μ.real univ * (w |y| * D |y|) + (∫ z, w |z| * D |z| ∂μ) ≤
      w |y| * (∫ z, D |z| ∂μ) + (∫ z, w |z| ∂μ) * D |y| := by
    filter_upwards [hs] with y hy
    have hc := integrable_const (μ := μ) (w |y| * D |y|)
    have h := integral_mono_ae (hc.add hi) ((hiD.const_mul (w |y|)).add
      (hiw.mul_const (D |y|))) (by
        filter_upwards [hs] with z hz
        exact pair_order hw hD hy hz)
    simp only [Pi.add_apply] at h
    rw [integral_add hc hi, integral_add (hiD.const_mul _) (hiw.mul_const _),
      integral_const, smul_eq_mul, integral_const_mul, integral_mul_const] at h
    exact h
  have h := integral_mono_ae ((hi.const_mul (μ.real univ)).add
    (integrable_const (∫ z, w |z| * D |z| ∂μ))) ((hiw.mul_const (∫ z, D |z| ∂μ)).add
      (hiD.const_mul (∫ z, w |z| ∂μ))) hpair
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.const_mul _) (integrable_const _),
    integral_add (hiw.mul_const _) (hiD.const_mul _), integral_const,
    smul_eq_mul, integral_const_mul, integral_mul_const, integral_const_mul] at h
  linarith only [h]

/-- The weighted mean of an increasing radial test is bounded by its
uniform mean, after accounting for the mass of the weight. -/
theorem shift_order_uniform (hc : 0 < c) (hw : ContinuousOn w (Icc 0 c))
    (hw' : AntitoneOn w (Icc 0 c)) (hD : ContinuousOn D (Icc 0 c))
    (hD' : MonotoneOn D (Icc 0 c)) :
    (∫ z in Ico (-c) c, w |z| * D |z|) ≤
      (∫ z in Ico (-c) c, w |z|) * ∫ z, D |z| ∂uniformLaw c := by
  have h := chebyshev_order (μ := volume.restrict (Ico (-c) c)) hw' hD'
    ((ae_restrict_mem measurableSet_Ico).mono fun _ hz => abs_mem_Icc hz)
    ((continuousOn_abs hw).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    ((continuousOn_abs hD).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    (((continuousOn_abs hw).mul (continuousOn_abs hD)).integrableOn_Icc.mono_set
      Ico_subset_Icc_self)
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ico_of_le (neg_le_self hc.le),
    show c - -c = 2 * c by ring] at h
  rw [integral_uniformLaw hc, intervalIntegral.integral_of_le (neg_le_self hc.le),
    ← integral_Ico_eq_integral_Ioc]
  field_simp
  linarith only [h]

/-- A general shift comparison on the whole real line, assuming only
integrability of the two expectations and the radial order conditions. -/
theorem shift_order_real_of_integrable (hw : AntitoneOn w (Ici 0))
    (hD : MonotoneOn D (Ici 0)) (x : ℝ)
    (h₀ : Integrable (fun z : ℝ => w |z| * D |z|))
    (h₁ : Integrable (fun z : ℝ => w |z| * D |x + z|)) :
    (∫ z : ℝ, w |z| * D |z|) ≤ ∫ z : ℝ, w |z| * D |x + z| := by
  have he (z : ℝ) : |x + z| = |-x - z| := by
    rw [show -x - z = -(x + z) by ring, abs_neg]
  simp only [he] at h₁ ⊢
  exact reflection_order (volume.measurePreserving_sub_left (-x))
    (ae_of_all _ fun z => sub_sub_cancel _ _) hw hD
    (ae_of_all _ fun z => ⟨abs_nonneg _, abs_nonneg _⟩) h₀ h₁

/-- Second moments suffice to integrate all translates of a radial test
with quadratic growth. -/
theorem integrable_radial_shift (hw : Integrable (fun z : ℝ => w |z|))
    (hw₂ : Integrable (fun z : ℝ => w |z| * z ^ 2)) (hD : MonotoneOn D (Ici 0))
    {C : ℝ} (hC : ∀ t, 0 ≤ t → |D t| ≤ C * (1 + t ^ 2)) (x : ℝ) :
    Integrable (fun z : ℝ => w |z| * D |x + z|) := by
  have hc : 0 ≤ C := by
    simpa using (abs_nonneg _).trans (hC 0 le_rfl)
  have hm : Monotone (fun t => D (max t 0)) := fun _ _ h =>
    hD (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ h)
  have hd : Measurable (fun z => D |x + z|) := by
    have h : Measurable (fun z : ℝ => |x + z|) := by fun_prop
    simpa only [Function.comp_def, max_eq_left (abs_nonneg (_ : ℝ))] using hm.measurable.comp h
  refine (((hw.norm.const_mul (1 + 2 * x ^ 2)).add (hw₂.norm.const_mul 2)).const_mul C).mono'
    (hw.aestronglyMeasurable.mul hd.aestronglyMeasurable) ?_
  filter_upwards with z
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg z)]
  refine (mul_le_mul_of_nonneg_left (hC _ (abs_nonneg (x + z))) (abs_nonneg _)).trans ?_
  rw [sq_abs]
  linarith only [mul_nonneg (mul_nonneg hc (abs_nonneg (w |z|))) (sq_nonneg (x - z))]

/-- Real-line version of the circular shift comparison with second moment
and quadratic growth hypotheses. -/
theorem shift_order_real (hw : AntitoneOn w (Ici 0)) (hD : MonotoneOn D (Ici 0))
    (hi : Integrable (fun z : ℝ => w |z|))
    (hi₂ : Integrable (fun z : ℝ => w |z| * z ^ 2))
    {C : ℝ} (hC : ∀ t, 0 ≤ t → |D t| ≤ C * (1 + t ^ 2)) (x : ℝ) :
    (∫ z : ℝ, w |z| * D |z|) ≤ ∫ z : ℝ, w |z| * D |x + z| := by
  exact shift_order_real_of_integrable hw hD x
    (by simpa using integrable_radial_shift hi hi₂ hD hC 0)
    (integrable_radial_shift hi hi₂ hD hC x)

end UnifBest
