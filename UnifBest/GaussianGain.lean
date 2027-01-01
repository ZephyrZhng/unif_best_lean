module

public import UnifBest.Localization
public import UnifBest.HighSNR
public import UnifBest.Width
import UnifBest.OutputEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The gain over Gaussian noise

A Gaussian input attains the Gaussian capacity bound for Gaussian noise.
For uniform noise the positive Lambert correction gives a strict deficit
at each finite power. The high-power comparison gives the limiting gain.
-/

public section

open Real MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace UnifBest

variable {u v : ℝ} {f : ℝ → ℝ}

private theorem gaussian_noise_at_scale {s : ℝ≥0} (hv : 0 < v) (hs : 0 < s)
    (hs' : (s : ℝ) = v ^ 2 / 3) : IsNoise v (gaussianPDFReal 0 s) := by
  have h := gaussian_isNoise hs
  rwa [hs', show 3 * (v ^ 2 / 3) = v ^ 2 by ring, sqrt_sq hv.le] at h

private theorem gaussian_output {s w : ℝ≥0} (hs : 0 < s) (hw : 0 < w) :
    outputLaw (law (gaussianPDFReal 0 w)) (law (gaussianPDFReal 0 s)) =
      law (gaussianPDFReal 0 (w + s)) := by
  rw [gaussian_test_law hs, gaussian_test_law hw, gaussian_test_law (add_pos hw hs),
    outputLaw, Measure.snd, jointLaw, Measure.map_map measurable_snd (by fun_prop)]
  simpa only [add_zero, Measure.conv, Function.comp_def] using
    (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := w) (v₂ := s))

private theorem gaussian_capacity_formula {s : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s)
    (hs' : (s : ℝ) = v ^ 2 / 3) :
    (capacity u (law (gaussianPDFReal 0 s))).toReal = 1 / 2 * log (1 + 3 * u / v ^ 2) := by
  have hn := gaussian_noise_at_scale hv hs hs'
  let w : ℝ≥0 := ⟨u, hu.le⟩
  have hw : 0 < w := NNReal.coe_pos.mp hu
  let μ := law (gaussianPDFReal 0 w)
  have ha : Admissible u μ := admissible_gaussian hw
  let := ha.probability
  have hout := gaussian_isNoise (add_pos hw hs)
  have he : entropy (outputDensity μ (gaussianPDFReal 0 s)) =
      entropy (gaussianPDFReal 0 (w + s)) := by
    have heq := hout.ae_eq_of_law_eq (hn.measurable_outputDensity μ)
      (fun y => integral_nonneg (fun _ => hn.nonneg _))
      ((gaussian_output hs hw).symm.trans (hn.outputLaw_density μ))
    unfold entropy
    congr 1
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have hlog : 1 / 2 * log (1 + 3 * u / v ^ 2) =
      1 / 2 * log (2 * π * exp 1 * (u + v ^ 2 / 3)) - entropy (gaussianPDFReal 0 s) := by
    rw [gaussian_entropy hs, hs', ← mul_sub, ← log_div (by positivity) (by positivity)]
    congr 2
    field_simp
    ring
  rw [hlog]
  refine le_antisymm (hn.capacity_gaussian hu hv) ?_
  apply le_trans _ (ENNReal.toReal_mono (hn.capacity_lt_top hu hv).ne
    (information_le_capacity ha _))
  rw [hn.information_eq_entropy_sub hv ha.finitePower, he, gaussian_entropy (add_pos hw hs),
    NNReal.coe_add, hs']
  exact le_rfl

/-- The capacity in nats of Gaussian noise of variance `v² / 3`. -/
theorem gaussian_capacity (hu : 0 < u) (hv : 0 < v) :
    (capacity u (gaussianReal 0 (v ^ 2 / 3).toNNReal)).toReal =
      1 / 2 * log (1 + 3 * u / v ^ 2) := by
  have hs : 0 < (v ^ 2 / 3).toNNReal := toNNReal_pos.mpr (by positivity)
  rw [← gaussian_test_law hs]
  exact gaussian_capacity_formula hu hv hs (coe_toNNReal _ (by positivity))

/-- At every finite positive power the gain is strictly below the limiting
constant. The Gaussian dual multiplier leaves a positive correction from
the Lambert series in the uniform channel. -/
theorem uniform_gaussian_gain_lt (hu : 0 < u) (hv : 0 < v) :
    (capacity u (uniformLaw v)).toReal - 1 / 2 * log (1 + 3 * u / v ^ 2) <
      1 / 2 * log (π * exp 1 / 6) := by
  let l := 1 / (2 * (u + v ^ 2 / 3))
  have hl : 0 < l := by unfold l; positivity
  have hρ : 0 < l * v ^ 2 := by positivity
  have hcap := (uniformDensity_isNoise hv).capacity_le_penalizedCapacity hl u
  rw [law_uniformDensity] at hcap
  have hJ : 0 < uniformJ (l * v ^ 2) :=
    lt_trans (by positivity) (width_change_infinite hρ).1
  have hc : (capacity u (uniformLaw v)).toReal ≤ l * u + uniformJ (l * v ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hcap.trans
      (ENNReal.ofReal_le_ofReal (add_le_add_right (penalized_uniform_le hl hv) _)))
  have hs : (capacity u (uniformLaw v)).toReal < l * u + gaussianTerm (l * v ^ 2) :=
    hc.trans_lt (add_lt_add_right (sub_pos.mp (uniformJ_loss_le_sinh hρ).1) _)
  have he : l * u + gaussianTerm (l * v ^ 2) =
      1 / 2 * log (1 + 3 * u / v ^ 2) + 1 / 2 * log (π * exp 1 / 6) := by
    have h₁ : l * u + l * v ^ 2 / 3 = 1 / 2 := by
      unfold l
      field_simp
    have h₂ : log (1 + 3 * u / v ^ 2) + log (π * exp 1 / 6) =
        log (π / (4 * (l * v ^ 2))) + 1 := by
      rw [← log_mul (by positivity) (by positivity),
        show (1 + 3 * u / v ^ 2) * (π * exp 1 / 6) =
          π / (4 * (l * v ^ 2)) * exp 1 by unfold l; field_simp; ring,
        log_mul (by positivity) (exp_pos _).ne', log_exp]
    unfold gaussianTerm
    linarith only [h₁, h₂]
  linarith only [he, hs]

/-- The strict bound is approached as the power tends to infinity. -/
theorem uniform_gaussian_gain_tendsto (hv : 0 < v) :
    Tendsto (fun u => (capacity u (uniformLaw v)).toReal - 1 / 2 * log (1 + 3 * u / v ^ 2))
      atTop (𝓝 (1 / 2 * log (π * exp 1 / 6))) := by
  have hs : 0 < (v ^ 2 / 3).toNNReal := toNNReal_pos.mpr (by positivity)
  have hs' := coe_toNNReal (v ^ 2 / 3) (by positivity)
  have ht := (gaussian_noise_at_scale hv hs hs').capacity_gap_tendsto hv
  have he : entropy (gaussianPDFReal 0 (v ^ 2 / 3).toNNReal) - log (2 * v) =
      1 / 2 * log (π * exp 1 / 6) := by
    rw [gaussian_entropy hs, hs',
      show 2 * π * exp 1 * (v ^ 2 / 3) = π * exp 1 / 6 * (2 * v) ^ 2 by ring,
      log_mul (by positivity) (by positivity), log_pow]
    norm_num
    ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [gaussian_capacity_formula hu hv hs hs']

/-- At fixed positive power the uniform law is the unique maximizer
of the gain over Gaussian noise. -/
theorem gaussian_gain_max (hu : 0 < u) (hv : 0 < v)
    (h : IsNoise v f) :
    let gain := fun ν : Measure ℝ => (capacity u ν).toReal - 1 / 2 * log (1 + 3 * u / v ^ 2)
    gain (law f) ≤ gain (uniformLaw v) ∧
      (gain (law f) = gain (uniformLaw v) ↔ law f = uniformLaw v) := by
  obtain ⟨hle, he⟩ := capacity_theorem u v hu hv f h
  dsimp only
  refine ⟨sub_le_sub ?_ le_rfl, ?_⟩
  · exact ENNReal.toReal_mono (uniform_capacity_lt_top hu hv).ne hle
  · rw [sub_left_inj, ← he]
    exact ⟨fun e => by
      simpa only [ENNReal.ofReal_toReal (h.capacity_lt_top hu hv).ne,
        ENNReal.ofReal_toReal (uniform_capacity_lt_top hu hv).ne] using
          congrArg ENNReal.ofReal e, congrArg ENNReal.toReal⟩

/-- The largest gain over Gaussian noise, with both channels defined by
their actual capacities. The maximum is witnessed by the uniform density. -/
theorem gaussian_gain_isGreatest (hu : 0 < u) (hv : 0 < v) :
    IsGreatest {a : ℝ | ∃ g : ℝ → ℝ, IsNoise v g ∧
      a = (capacity u (law g)).toReal - (capacity u (gaussianReal 0 (v ^ 2 / 3).toNNReal)).toReal}
      ((capacity u (uniformLaw v)).toReal - 1 / 2 * log (1 + 3 * u / v ^ 2)) := by
  rw [gaussian_capacity hu hv]
  constructor
  · exact ⟨uniformDensity v, uniformDensity_isNoise hv, by rw [law_uniformDensity]⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact (gaussian_gain_max hu hv hg).1

end UnifBest
