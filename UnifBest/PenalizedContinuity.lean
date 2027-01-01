module

public import UnifBest.OutputEntropy

/-!
# Continuity of penalized capacity in the noise density

A Gaussian test at half of the multiplier gives a uniform power bound
for all inputs with nonnegative penalized information. The zero input
therefore allows the same power restriction on the entire fixed-variance
class. The entropy estimate and contraction under convolution now apply
uniformly to the inputs that can affect the supremum.
-/

public section

open Real MeasureTheory Filter
open scoped Topology

namespace UnifBest

variable {v l P A b : ℝ} {f g : ℝ → ℝ} {μ : Measure ℝ}

namespace IsNoise

variable (hf : IsNoise v f) (hg : IsNoise v g)

include hf in
theorem penalizedCapacity_nonneg (hl : 0 < l) : 0 ≤ penalizedCapacity l (law f) := by
  have h := le_penalizedCapacity (admissible_zero le_rfl).finitePower
    (hf.penalizedValues_bddAbove hl)
  simp at h
  exact ENNReal.toReal_nonneg.trans h

/-- One power cutoff works simultaneously for the whole class. -/
theorem exists_common_power_cutoff (hv : 0 < v) (hl : 0 < l) :
    ∃ P : ℝ, 0 < P ∧ ∀ (f : ℝ → ℝ), IsNoise v f → ∀ μ : Measure ℝ,
      IsProbabilityMeasure μ → Integrable (fun x => x ^ 2) μ →
      0 ≤ (information μ (law f)).toReal - l * (∫ x, x ^ 2 ∂μ) →
      (∫ x, x ^ 2 ∂μ) ≤ P := by
  let B := log (√6 / (2 * v)) + log (2 * π * (1 / (2 * (l / 2)))) / 2 + l / 2 * (v ^ 2 / 3)
  refine ⟨max 1 (B / (l / 2)), lt_max_of_lt_left one_pos, ?_⟩
  intro f h μ hμ hi hn
  have he := h.entropy_gap.1
  rw [minEntropy, h.peak_eq, ENNReal.toReal_ofReal h.pos_zero.le] at he
  have hlog := log_le_log h.pos_zero (h.density_bound hv 0)
  refine le_max_of_le_right ((le_div_iff₀ (half_pos hl)).mpr ?_)
  unfold B
  linarith only [he, hlog, hn, (h.information_penalized_gaussian (half_pos hl) hi).2]

include hf hg in
/-- Compare two mutual informations using only the density and power
bounds. Both test parameters can be chosen independently of the input. -/
theorem information_sub_le [IsProbabilityMeasure μ] (hv : 0 < v)
    (hi : Integrable (fun x => x ^ 2) μ) (hp : (∫ x, x ^ 2 ∂μ) ≤ P)
    (hA : 0 ≤ A) (hb : 0 < b) :
    (information μ (law f)).toReal - (information μ (law g)).toReal ≤
      2 * (√6 / (2 * v) + A) * (∫ x, |f x - g x|) + b * (2 * P + 4 * v ^ 2 / 3) +
        2 * exp (-A) * ∫ x : ℝ, exp (-b * x ^ 2) := by
  have ho := ((hf.outputDensity_bounds hv hi).entropy_sub_le (hg.outputDensity_bounds hv hi)
    hA hb)
  rw [(hf.outputDensity_secondMoment hi).2, (hg.outputDensity_secondMoment hi).2] at ho
  have hn := (hf.entropyBounds hv).entropy_sub_le (hg.entropyBounds hv) hA hb
  rw [hf.secondMoment, hg.secondMoment] at hn
  have hd := mul_le_mul_of_nonneg_left (hf.outputDensity_contraction hg μ)
    (show 0 ≤ √6 / (2 * v) + A by positivity)
  rw [hf.information_eq_entropy_sub hv hi, hg.information_eq_entropy_sub hv hi]
  linarith only [(abs_le.mp ho).2, (abs_le.mp hn).1, hd, mul_le_mul_of_nonneg_left hp hb.le]

include hf hg in
private theorem capacity_difference (hv : 0 < v) (hl : 0 < l) (hP : 0 < P)
    (hcut : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x => x ^ 2) μ →
      0 ≤ (information μ (law f)).toReal - l * (∫ x, x ^ 2 ∂μ) →
      (∫ x, x ^ 2 ∂μ) ≤ P)
    (hA : 0 ≤ A) (hb : 0 < b) :
    penalizedCapacity l (law f) ≤ penalizedCapacity l (law g) +
      (2 * (√6 / (2 * v) + A) * (∫ x, |f x - g x|) + b * (2 * P + 4 * v ^ 2 / 3) +
        2 * exp (-A) * ∫ x : ℝ, exp (-b * x ^ 2)) := by
  apply penalizedCapacity_le
  intro μ hμ hi
  rcases le_total 0 ((information μ (law f)).toReal - l * (∫ x, x ^ 2 ∂μ)) with hn | hn
  · have hp := hcut μ hμ hi hn
    linarith only [hf.information_sub_le hg hv hi hp hA hb,
      le_penalizedCapacity hi (hg.penalizedValues_bddAbove hl)]
  · have h₁ : 0 ≤ ∫ x, |f x - g x| := integral_nonneg fun _ => abs_nonneg _
    have h₂ : 0 ≤ ∫ x : ℝ, exp (-b * x ^ 2) := integral_nonneg fun _ => (exp_pos _).le
    exact hn.trans (add_nonneg (hg.penalizedCapacity_nonneg hl) (by positivity))

/-- Uniform continuity for the L¹ metric at fixed positive variance
and multiplier. -/
theorem penalizedCapacity_uniform_estimate (hv : 0 < v) (hl : 0 < l)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f g : ℝ → ℝ), IsNoise v f → IsNoise v g → (∫ x, |g x - f x|) < δ →
      |penalizedCapacity l (law g) - penalizedCapacity l (law f)| < ε := by
  obtain ⟨P, hP, hcut⟩ := exists_common_power_cutoff hv hl
  let K := 2 * P + 4 * v ^ 2 / 3
  have hK : 0 < K := by unfold K; positivity
  let b := ε / 3 / K
  have hb : 0 < b := by unfold b; positivity
  have he : b * K = ε / 3 := div_mul_cancel₀ _ hK.ne'
  let G := ∫ x : ℝ, exp (-b * x ^ 2)
  have ht : Tendsto (fun A : ℝ => 2 * exp (-A) * G) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2).mul_const G
  obtain ⟨A, hA, hG⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  let L := 2 * (√6 / (2 * v) + A)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨ε / 3 / L, by positivity, ?_⟩
  intro f g hf hg hd
  have hd' := (lt_div_iff₀ hL).mp hd
  have hsmall : L * (∫ x, |g x - f x|) + b * K + 2 * exp (-A) * G < ε := by
    change 2 * exp (-A) * G < ε / 3 at hG
    linarith only [hd', he, hG]
  have h₁ := hg.capacity_difference hf hv hl hP (hcut g hg) hA hb
  have h₂ := hf.capacity_difference hg hv hl hP (hcut f hf) hA hb
  simp only [abs_sub_comm (f _) (g _)] at h₂
  dsimp only [L, K, G] at hsmall
  rw [abs_lt]
  constructor <;> linarith only [hsmall, h₁, h₂]

include hf in
theorem tendsto_penalizedCapacity_of_eventually {ι : Type*} {L : Filter ι}
    (hv : 0 < v) (hl : 0 < l) {F : ι → ℝ → ℝ}
    (hF : ∀ᶠ i in L, IsNoise v (F i))
    (ht : Tendsto (fun i => ∫ x, |F i x - f x|) L (𝓝 0)) :
    Tendsto (fun i => penalizedCapacity l (law (F i))) L (𝓝 (penalizedCapacity l (law f))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := penalizedCapacity_uniform_estimate hv hl hε
  filter_upwards [hF, ht.eventually (gt_mem_nhds hδ)] with i hi hd
  rw [Real.dist_eq]
  exact h _ _ hf hi hd

include hf in
/-- The continuity in Lemma 4 for sequences of densities in the class. -/
theorem tendsto_penalizedCapacity (hv : 0 < v) (hl : 0 < l) {F : ℕ → ℝ → ℝ}
    (hF : ∀ n, IsNoise v (F n))
    (ht : Tendsto (fun n => ∫ x, |F n x - f x|) atTop (𝓝 0)) :
    Tendsto (fun n => penalizedCapacity l (law (F n))) atTop (𝓝 (penalizedCapacity l (law f))) :=
  hf.tendsto_penalizedCapacity_of_eventually hv hl (Eventually.of_forall hF) ht

include hf in
/-- Almost-everywhere convergence suffices on the class, by Scheffé’s lemma. -/
theorem tendsto_penalizedCapacity_of_ae {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    (hv : 0 < v) (hl : 0 < l) {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in L, IsNoise v (F i))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => F i x) L (𝓝 (f x))) :
    Tendsto (fun i => penalizedCapacity l (law (F i))) L (𝓝 (penalizedCapacity l (law f))) :=
  hf.tendsto_penalizedCapacity_of_eventually hv hl hF (hf.tendsto_integral_abs_sub hF ht)

end IsNoise
end UnifBest
