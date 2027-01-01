module

public import UnifBest.Duality

/-!
# Dilating a noise density in Lemma 4

A change of variables identifies the law of the scaled density with the
pushforward under dilation. Simultaneous scaling of both channel variables
then transfers the power penalty to the original scale.
-/

public section

open MeasureTheory

namespace UnifBest

variable {v d : ℝ} {f g : ℝ → ℝ}

/-- The factor `1 / d` compensates for the change in Lebesgue measure.
Only the almost-everywhere relation between density representatives matters. -/
theorem law_scale_of_ae (hd : 0 < d) (hg : ∀ᵐ x ∂volume, g x = f (x / d) / d) :
    law g = (law f).map (d * ·) := by
  have hm : MeasurableEmbedding (d * ·) := (MeasurableEquiv.mulLeft₀ d hd.ne').measurableEmbedding
  let w (x : ℝ) := ENNReal.ofReal (f (x / d))
  have he : law g = (volume.map (d * ·)).withDensity w := by
    rw [law, Real.map_volume_mul_left hd.ne', abs_of_pos (inv_pos.mpr hd),
      withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_congr_ae
    filter_upwards [hg] with x hx
    rw [hx, div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (inv_pos.mpr hd).le]
    rfl
  rw [he]
  ext1 s hs
  rw [law, withDensity_apply _ hs, Measure.map_apply hm.measurable hs,
    withDensity_apply _ (hm.measurable hs), hm.restrict_map, hm.lintegral_map]
  simp only [w, mul_div_cancel_left₀ _ hd.ne']

/-- Scaling the density by `d` multiplies the power penalty by `d²`. -/
theorem IsNoise.penalizedCapacity_scale (h : IsNoise v f) (l : ℝ) (hd : 0 < d)
    (hg : ∀ᵐ x ∂volume, g x = f (x / d) / d) :
    penalizedCapacity l (law g) = penalizedCapacity (d ^ 2 * l) (law f) := by
  let := h.probability
  rw [law_scale_of_ae hd hg]
  exact UnifBest.penalizedCapacity_scale l (law f) hd

end UnifBest
