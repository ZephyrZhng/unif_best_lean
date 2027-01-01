module

public import UnifBest.BoundedNoise
public import UnifBest.ShiftOrder

/-!
# Symmetric noise on a compact interval

A radial weight defines a symmetric representative on the closed
interval. Integration uses the half-open period of the residue map,
since the law with this density gives no mass to the right endpoint.
-/

public section

open MeasureTheory Set

namespace UnifBest

variable {c : ℝ} {w f D : ℝ → ℝ}

private theorem compact_ae_of_measurable (hm : Measurable f)
    (hf : ∀ z : ℝ, f z = if |z| ≤ c then w |z| else 0) :
    ∀ᵐ z ∂law f, z ∈ Ico (-c) c := by
  rw [law, ae_withDensity_iff hm.ennreal_ofReal]
  filter_upwards [Measure.ae_ne volume c] with z hz hpos
  have hle : |z| ≤ c := by
    by_contra h
    exact hpos (by simp [hf z, h])
  exact ⟨(abs_le.mp hle).1, (abs_le.mp hle).2.lt_of_ne hz⟩

private theorem compact_integrable_of_continuousOn [IsProbabilityMeasure (law f)]
    (hm : Measurable f) (hf : ∀ z : ℝ, f z = if |z| ≤ c then w |z| else 0)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-c) c)) : Integrable g (law f) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (compact_ae_of_measurable hm hf)]
  exact hg.integrableOn_Icc.mono_set Ico_subset_Icc_self

/-- The support comparison needs no log-concavity assumption on the
compactly supported density. -/
theorem compact_noise (hc : 0 < c) (hw : ContinuousOn w (Icc 0 c))
    (hw' : AntitoneOn w (Icc 0 c)) (hw₀ : ∀ t ∈ Icc 0 c, 0 < w t)
    (hf : ∀ z : ℝ, f z = if |z| ≤ c then w |z| else 0)
    (hp : IsProbabilityMeasure (law f)) : BoundedNoise f := by
  have hm : Measurable f := by
    have hcont : Continuous (fun z : ℝ => w (min |z| c)) :=
      hw.comp_continuous (continuous_abs.min continuous_const)
        (fun z => ⟨le_min (abs_nonneg z) hc.le, min_le_right _ _⟩)
    have he : f = fun z => if |z| ≤ c then w (min |z| c) else 0 := by
      funext z
      rw [hf z]
      split
      · rw [min_eq_left (by assumption)]
      · rfl
    rw [he]
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      hcont.measurable measurable_const
  refine ⟨hm, ?_, hp, ?_, compact_integrable_of_continuousOn hm hf (by fun_prop), ?_⟩
  · intro z
    rw [hf z]
    split
    · exact (hw₀ _ ⟨abs_nonneg _, by assumption⟩).le
    · exact le_rfl
  · intro z
    rw [hf z, hf (-z), abs_neg]
  · intro z
    have hzero : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, hc.le⟩
    rw [hf z, hf 0, abs_zero, ite_eq_left hc.le]
    split
    · exact hw' hzero ⟨abs_nonneg _, by assumption⟩ (abs_nonneg _)
    · exact (hw₀ 0 hzero).le

theorem compact_ae (h : BoundedNoise f)
    (hf : ∀ z : ℝ, f z = if |z| ≤ c then w |z| else 0) :
    ∀ᵐ z ∂law f, z ∈ Ico (-c) c :=
  compact_ae_of_measurable h.measurable hf

theorem compact_integral (h : BoundedNoise f)
    (hf : ∀ z : ℝ, f z = if |z| ≤ c then w |z| else 0) (g : ℝ → ℝ) :
    (∫ z, g z ∂law f) = ∫ z in Ico (-c) c, w |z| * g z := by
  have he : (fun z => f z * g z) =
      (Icc (-c) c).indicator (fun z => w |z| * g z) := by
    funext z
    simp [hf z, abs_le, indicator, ite_mul]
  rw [← h.integral_mul, he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ico]

theorem compact_radial_integrable (h : BoundedNoise f)
    (hf : ∀ z : ℝ, f z = if |z| ≤ c then w |z| else 0)
    (hD : ContinuousOn D (Icc 0 c)) : Integrable (fun z => D |z|) (law f) := by
  have := h.probability
  exact compact_integrable_of_continuousOn h.measurable hf
    (hD.comp' continuous_abs.continuousOn fun z hz => ⟨abs_nonneg _, abs_le.mpr hz⟩)

end UnifBest
