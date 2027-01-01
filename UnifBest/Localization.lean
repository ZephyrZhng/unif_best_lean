module

public import UnifBest.Decomposition
public import UnifBest.CompactAll
public import UnifBest.StraightComparison
public import UnifBest.TruncateNoise
public import UnifBest.ChannelConvex
public import UnifBest.PenalizedContinuity
public import UnifBest.UniformSolution

/-!
# Localization and uniqueness

The affine-log condition is closed for pointwise limits in the
fixed-variance class. This lets us pass to the limit directly in
the defining identity, including when the support tends to infinity.

For each perturbation size, take a limit of bounded-support maximizers.
If a nonuniform noise did at least as well as uniform, each such limit
would be at least as far from uniform as that noise. As the perturbation
vanishes, a subsequence would give a nonuniform maximizer in the reduced
family.
-/

public section
open Filter MeasureTheory Real
open scoped Topology

namespace UnifBest

variable {v l ε D : ℝ} {f g k : ℝ → ℝ}

/-- Closedness of the shape constraint. The strict inequalities in its
premise hold eventually, and the logs are evaluated at positive values. -/
theorem StraightTail.of_tendsto {F : ℕ → ℝ → ℝ} (h : IsNoise v f)
    (hs : ∀ n, StraightTail (F n)) (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    StraightTail f := by
  intro x y z w hx hxy hyz hzw hd hw
  have hp {a : ℝ} (ha : 0 ≤ a) (haw : a < w) : 0 < f a :=
    hw.trans_le (h.antitoneOn ha (ha.trans haw.le) haw.le)
  have hlx := (ht x).log (hp hx (hxy.trans (hyz.trans hzw))).ne'
  have hly := (ht y).log (hp (hx.trans hxy.le) (hyz.trans hzw)).ne'
  have hlz := (ht z).log (hp (hx.trans (hxy.trans hyz).le) hzw).ne'
  refine tendsto_nhds_unique_of_eventuallyEq ((hly.sub hlx).mul_const (z - x))
    ((hlz.sub hlx).mul_const (y - x)) ?_
  filter_upwards [(ht x).eventually_lt (ht 0) hd,
    (ht w).eventually (lt_mem_nhds hw)] with n hn hn'
  exact hs n x y z w hx hxy hyz hzw hn hn'

/-- Equation (34). -/
@[expose] noncomputable def perturbed (l v ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  penalizedCapacity l (law f) + ε * noiseDistance f (uniformDensity v)

theorem perturbed_strict (hv : 0 < v) (hl : 0 < l) (he : 0 < ε)
    (hf : IsNoise v f) (hg : IsNoise v g) (hk : IsNoise v k) (hne : law g ≠ law k)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hm : ∀ x, f x = s * g x + (1 - s) * k x) :
    perturbed l v ε f < s * perturbed l v ε g + (1 - s) * perturbed l v ε k := by
  have hc := penalizedCapacity_convex hl hg hk hf hs.le (sub_nonneg.mpr hs'.le)
    (by ring) (ae_of_all _ hm)
  have hd := hg.noiseDistance_strict hk (uniformDensity_isNoise hv) hne hs hs'
  rw [← funext hm] at hd
  unfold perturbed
  linarith only [hc, mul_lt_mul_of_pos_left hd he]


theorem IsNoise.tendsto_perturbed (h : IsNoise v f) (hv : 0 < v) (hl : 0 < l)
    {F : ℕ → ℝ → ℝ} (hF : ∀ n, IsNoise v (F n))
    (ht : Tendsto (fun n => ∫ x, |F n x - f x|) atTop (𝓝 0))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 ε)) :
    Tendsto (fun n => perturbed l v (e n) (F n)) atTop (𝓝 (perturbed l v ε f)) :=
  (h.tendsto_penalizedCapacity hv hl hF ht).add (he.mul
    (h.tendsto_noiseDistance (uniformDensity_isNoise hv) hv (Eventually.of_forall hF) ht))

/-- An extremizer on a bounded interval cannot be the midpoint of
distinct feasible densities. -/
theorem bounded_straight_max (hv : 0 < v) (hl : 0 < l) (he : 0 < ε) (hD : v ≤ D) :
    ∃ f, IsNoise v f ∧ StraightTail f ∧ (∀ x, D < |x| → f x = 0) ∧
      ∀ g, IsNoise v g → (∀ x, D < |x| → g x = 0) → perturbed l v ε g ≤ perturbed l v ε f := by
  obtain ⟨f, hf, hcut, hmax⟩ := bounded_noise_max hv hD (perturbed l v ε)
    (fun _ _ hF h ht => h.tendsto_perturbed hv hl hF ht tendsto_const_nhds)
  refine ⟨f, hf, ?_, hcut, hmax⟩
  by_contra hns
  obtain ⟨g, k, hg, hk, hgD, hkD, hne, hmix⟩ := hf.decompose hcut hns
  have hlt := perturbed_strict hv hl he hf hg hk hne (s := 1/2)
    (by norm_num) (by norm_num) hmix
  linarith only [hlt, hmax g hg hgD, hmax k hk hkD]

/-- Strictness on the affine-log class, including the case where the
representative differs at a boundary from the model density. -/
theorem IsNoise.straight_le (h : IsNoise v f) (hv : 0 < v) (hl : 0 < l)
    (hs : StraightTail f) (hr : ReducedComparison) :
    penalizedCapacity l (law f) ≤ uniformJ (l * v ^ 2) := by
  by_cases he : law f = uniformLaw v
  · rw [he, uniform_penalized hl hv]
  · exact (h.straight_comparison hv hl hs he hr).le


/-- Truncate and restore variance. Compactness then gives a single
affine-log competitor dominating the original perturbed objective. -/
theorem IsNoise.exists_straight_ge (h : IsNoise v f) (hv : 0 < v) (hl : 0 < l)
    (he : 0 < ε) :
    ∃ g, IsNoise v g ∧ StraightTail g ∧ perturbed l v ε f ≤ perturbed l v ε g := by
  obtain ⟨F, hF, hcut, ht⟩ := h.approximate_bounded hv
  have hseq (n : ℕ) :
      ∃ g, IsNoise v g ∧ StraightTail g ∧ perturbed l v ε (F n) ≤ perturbed l v ε g := by
    obtain ⟨D, hD, hFD⟩ := hcut n
    obtain ⟨g, hg, hs, _, hmax⟩ := bounded_straight_max hv hl he hD
    exact ⟨g, hg, hs, hmax _ (hF n) hFD⟩
  choose G hG hs hle using hseq
  obtain ⟨φ, g, hφ, hg, hp, hL⟩ := compact_noise_all hv hG
  refine ⟨g, hg, StraightTail.of_tendsto hg (fun n => hs (φ n)) hp, ?_⟩
  exact le_of_tendsto_of_tendsto
    ((h.tendsto_perturbed hv hl hF ht (tendsto_const_nhds (x := ε))).comp hφ.tendsto_atTop)
    (hg.tendsto_perturbed hv hl (fun n => hG (φ n)) hL tendsto_const_nhds)
    (Eventually.of_forall fun n => hle (φ n))

/-- Lemma 4. The distance term enforces uniqueness even though a
strict bound need not survive approximation by bounded supports. -/
theorem localization (hr : ReducedComparison) : StrictPenalizedComparison := by
  intro l v hl hv f hf hne
  by_contra! hle
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have he₀ : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF hs hmax using fun n => hf.exists_straight_ge hv hl (he n)
  have hdist (n : ℕ) : noiseDistance f (uniformDensity v) ≤ noiseDistance (F n) (uniformDensity v) := by
    have h₁ := (hF n).straight_le hv hl (hs n) hr
    have h₂ := hmax n
    unfold perturbed at h₂
    apply le_of_mul_le_mul_left _ (he n)
    linarith only [h₁, h₂, hle]
  obtain ⟨φ, g, hφ, hg, hp, hL⟩ := compact_noise_all hv hF
  have hsg := StraightTail.of_tendsto hg (fun n => hs (φ n)) hp
  have hw := uniformDensity_isNoise hv
  have hpos := hf.noiseDistance_pos hw (by rwa [law_uniformDensity])
  have hd := hg.tendsto_noiseDistance hw hv (Eventually.of_forall fun n => hF (φ n)) hL
  have hng : law g ≠ uniformLaw v := by
    intro hu
    have hz := (hg.noiseDistance_eq_zero_iff hw).mpr (by rwa [law_uniformDensity])
    exact (hpos.trans_le (ge_of_tendsto hd (Eventually.of_forall fun n => hdist (φ n)))).ne hz.symm
  have hlim := hg.tendsto_perturbed hv hl (fun n => hF (φ n)) hL (he₀.comp hφ.tendsto_atTop)
  have h₃ : uniformJ (l * v ^ 2) ≤ perturbed l v 0 g := by
    apply ge_of_tendsto hlim
    exact Eventually.of_forall fun n => le_trans (hle.trans
      (le_add_of_nonneg_right (mul_nonneg (he (φ n)).le (noiseDistance_nonneg f _)))) (hmax (φ n))
  simp only [perturbed, zero_mul, add_zero] at h₃
  exact (hg.straight_comparison hv hl hsg hng hr).not_ge h₃

/-- Equation (33) for all nonuniform symmetric log-concave densities. -/
theorem strict_penalized_comparison : StrictPenalizedComparison :=
  localization reduced_comparison

/-- Theorem 1. Optimality and uniqueness at each positive input power. -/
theorem capacity_theorem : CapacityStatement :=
  capacity_of_strict_penalized strict_penalized_comparison

/-- Strict residue-loss comparison (10) at every positive multiplier. -/
theorem IsNoise.residue_comparison (h : IsNoise v f) (hl : 0 < l) (hv : 0 < v)
    (hne : law f ≠ uniformLaw v) :
    (InformationTheory.klDiv (uniformLaw v) ((gaussianReference l).map (residue v))).toReal <
      entropy f - log (2 * v) + outputLoss l (law f) :=
  (h.goal_iff_target hl hv).mp (strict_penalized_comparison l v hl hv f h hne)

/-- A strict comparison with the other equality case of Theorem 2. -/
theorem laplace_capacity_lt {u : ℝ} (hu : 0 < u) (hv : 0 < v) :
    capacity u (laplaceLaw (v / √6)) < capacity u (uniformLaw v) :=
  laplace_capacity_lt_of_capacityStatement capacity_theorem hu hv

end UnifBest
