module

public import UnifBest.NoiseDistance
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Compactness on a fixed interval for Lemma 4

A pointwise cluster point of uniformly bounded densities is nonincreasing
on the positive axis. Restricting the cluster point to the rationals and
its countably many discontinuities yields a subsequence converging at every
point. Pointwise convergence preserves the full log-concavity condition.
On common bounded support dominated convergence preserves mass and variance.
-/

public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace UnifBest

variable {v D : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

/-- Squeeze at a positive continuity point between values at two rational
points. The sequence only needs to be monotone in the spatial argument. -/
private theorem tendsto_of_rationals {x : ℝ} (hx : 0 < x) (hc : ContinuousAt f x)
    (hm : ∀ n, AntitoneOn (F n) (Ici 0))
    (hq : ∀ q : ℚ, Tendsto (fun n => F n q) atTop (𝓝 (f q))) :
    Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨a, b, hab, hs⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hc.preimage_mem_nhds (Ioi_mem_nhds hy))
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hab.2
    have hh : y < f q := hs ⟨hab.1.trans hxq, hqb⟩
    filter_upwards [(hq q).eventually (lt_mem_nhds hh)] with n hn
    exact lt_of_lt_of_le hn (hm n hx.le (hx.trans hxq).le hxq.le)
  · intro y hy
    obtain ⟨a, b, hab, hs⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hc.preimage_mem_nhds (Iio_mem_nhds hy))
    obtain ⟨q, haq, hqx⟩ := exists_rat_btwn (max_lt hab.1 hx)
    obtain ⟨haq', hq'⟩ := max_lt_iff.mp haq
    have hh : f q < y := hs ⟨haq', hqx.trans hab.2⟩
    filter_upwards [(hq q).eventually (gt_mem_nhds hh)] with n hn
    exact lt_of_le_of_lt (hm n hq'.le hx.le hqx.le) hn

/-- A Helly selection argument for the even, radially nonincreasing noise
densities. Compactness of all coordinates is used only for a cluster point.
Sequential compactness is needed on a countable set of coordinates. -/
theorem noise_pointwise_subsequence (hv : 0 < v) (hF : ∀ n, IsNoise v (F n)) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono φ ∧
      ∀ x : ℝ, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
  let K := (univ : Set ℝ).pi (fun _ => Icc (0 : ℝ) (√6 / (2 * v)))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem : map F atTop ≤ 𝓟 K :=
    le_principal_iff.mpr (show ∀ᶠ n in atTop, F n ∈ K from
      Eventually.of_forall fun n x _ => ⟨(hF n).nonneg x, (hF n).density_bound hv x⟩)
  obtain ⟨f, _, hf⟩ := hK.exists_mapClusterPt hmem
  have hm : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    exact (isClosed_le (continuous_apply y) (continuous_apply x)).mem_of_mapClusterPt hf
      (Eventually.of_forall fun n => (hF n).antitoneOn hx hy hxy)
  have he (x : ℝ) : f |x| = f x :=
    (isClosed_eq (continuous_apply |x|) (continuous_apply x)).mem_of_mapClusterPt hf
      (Eventually.of_forall fun n => (hF n).abs_eq x)
  let s := Set.range (fun q : ℚ => (q : ℝ)) ∪
    {x | x ∈ Ici 0 ∧ ¬ ContinuousWithinAt f (Ici 0) x}
  have hs : s.Countable := (countable_range _).union hm.countable_not_continuousWithinAt
  let : Countable s := hs.to_subtype
  let R (g : ℝ → ℝ) (x : s) := g x
  have hR : Continuous R := continuous_pi fun x => continuous_apply x.val
  obtain ⟨φ, hφ, hlim⟩ := (hf.continuousAt_comp hR.continuousAt).tendsto_subseq
  have ht (x : ℝ) (hx : x ∈ s) : Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) :=
    tendsto_pi_nhds.mp hlim ⟨x, hx⟩
  have hq (q : ℚ) : Tendsto (fun n => F (φ n) q) atTop (𝓝 (f q)) :=
    ht _ (Or.inl (mem_range_self q))
  have hp (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
    rcases hx.eq_or_lt with rfl | hx
    · simpa using hq 0
    by_cases hc : ContinuousWithinAt f (Ici 0) x
    · exact tendsto_of_rationals hx (hc.continuousAt (Ici_mem_nhds hx))
        (fun n => (hF (φ n)).antitoneOn) hq
    · exact ht _ (Or.inr ⟨hx.le, hc⟩)
  refine ⟨φ, f, hφ, fun x => ?_⟩
  simpa only [he x, fun n => (hF (φ n)).abs_eq x] using hp |x| (abs_nonneg x)

/-- Strict positivity at the two endpoints eventually holds for the
approximants. Exponentiating the chord inequality gives both positivity
and log-concavity at the intermediate point in the limit. -/
theorem noise_logConcave_of_tendsto (hF : ∀ n, IsNoise v (F n))
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ConcaveOn ℝ {x : ℝ | 0 < f x} (fun x => log (f x)) := by
  have hb {x y a b : ℝ} (hx : 0 < f x) (hy : 0 < f y) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a + b = 1) :
      exp (a * log (f x) + b * log (f y)) ≤ f (a • x + b • y) := by
    have hx' := ((ht x).log hx.ne').const_mul a
    have hy' := ((ht y).log hy.ne').const_mul b
    apply le_of_tendsto_of_tendsto (hx'.add hy').rexp (ht _)
    filter_upwards [(ht x).eventually (lt_mem_nhds hx), (ht y).eventually (lt_mem_nhds hy)]
      with n hnx hny
    have h := exp_le_exp.mpr ((hF n).logConcave.2 hnx hny ha hb hab)
    rwa [exp_log ((hF n).logConcave.1 hnx hny ha hb hab)] at h
  constructor
  · intro x hx y hy a b ha hb' hab
    exact (exp_pos _).trans_le (hb hx hy ha hb' hab)
  · intro x hx y hy a b ha hb' hab
    have h := hb hx hy ha hb' hab
    exact (log_exp _).symm.trans_le (log_le_log (exp_pos _) h)

variable {g : ℝ → ℝ}

/-- Apply dominated convergence to either the mass or the second moment. -/
private theorem dominated_integral_eq {c : ℝ} (hg : Integrable g)
    (hm : ∀ n, Measurable (F n)) (hn : ∀ n x, 0 ≤ F n x)
    (hB : ∀ n x, F n x ≤ g x) (hi : ∀ n, (∫ x, F n x) = c)
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f ∧ (∫ x, f x) = c := by
  have hb (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ g x := by
    rw [Real.norm_of_nonneg (hn n x)]
    exact hB n x
  have hf := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ht)
  refine ⟨hg.mono' hf.aestronglyMeasurable (ae_of_all _ fun x =>
    le_of_tendsto ((ht x).norm) (Eventually.of_forall fun n => hb n x)), ?_⟩
  have h := tendsto_integral_of_dominated_convergence g
    (fun n => (hm n).aestronglyMeasurable) hg (fun n => ae_of_all _ (hb n)) (ae_of_all _ ht)
  simp only [hi] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Closedness of the class for pointwise convergence under envelopes
on mass and second moment. -/
theorem isNoise_of_tendsto_dominated (hF : ∀ n, IsNoise v (F n))
    (hg : Integrable g) (hg₂ : Integrable (fun x => g x * x ^ 2))
    (hB : ∀ n x, F n x ≤ g x)
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) : IsNoise v f := by
  have hm := measurable_of_tendsto_metrizable (fun n => (hF n).measurable)
    (tendsto_pi_nhds.mpr ht)
  have hn (x : ℝ) : 0 ≤ f x :=
    ge_of_tendsto (ht x) (Eventually.of_forall fun n => (hF n).nonneg x)
  obtain ⟨hi, hmass⟩ := dominated_integral_eq hg (fun n => (hF n).measurable)
    (fun n => (hF n).nonneg) hB (fun n => (hF n).integral) ht
  obtain ⟨hi₂, hvar⟩ := dominated_integral_eq (F := fun n x => F n x * x ^ 2)
    (f := fun x => f x * x ^ 2) (c := v ^ 2 / 3) hg₂
    (fun n => (hF n).measurable.mul (by fun_prop))
    (fun n x => mul_nonneg ((hF n).nonneg x) (sq_nonneg _))
    (fun n x => mul_le_mul_of_nonneg_right (hB n x) (sq_nonneg _))
    (fun n => ((hF n).integral_mul (fun x => x ^ 2)).trans (hF n).secondMoment)
    (fun x => (ht x).mul_const (x ^ 2))
  refine ⟨hm, hn, ?_, ?_, noise_logConcave_of_tendsto hF ht, ?_, ?_⟩
  · constructor
    rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn), hmass, ENNReal.ofReal_one]
  · intro x
    exact tendsto_nhds_unique (ht x) ((ht (-x)).congr' (Eventually.of_forall
      fun n => ((hF n).symmetric x).symm))
  · rw [law, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] using hi₂
  · rw [law, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] using hvar

/-- Sequential compactness with convergence everywhere, including endpoints
where the values of the density representative may jump. -/
theorem compact_noise_pointwise (hv : 0 < v) (hF : ∀ n, IsNoise v (F n))
    (hg : Integrable g) (hg₂ : Integrable (fun x => g x * x ^ 2))
    (hB : ∀ n x, F n x ≤ g x) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono φ ∧ IsNoise v f ∧
      (∀ x, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => ∫ x, |F (φ n) x - f x|) atTop (𝓝 0) := by
  obtain ⟨φ, f, hφ, ht⟩ := noise_pointwise_subsequence hv hF
  have hF' := fun n => hF (φ n)
  have hf := isNoise_of_tendsto_dominated hF' hg hg₂ (fun n => hB (φ n)) ht
  exact ⟨φ, f, hφ, hf, ht, hf.tendsto_integral_abs_sub
    (Eventually.of_forall hF') (ae_of_all _ ht)⟩

/-- A version convenient for applications to continuity of integral functionals. -/
theorem compact_noise_dominated (hv : 0 < v) (hF : ∀ n, IsNoise v (F n))
    (hg : Integrable g) (hg₂ : Integrable (fun x => g x * x ^ 2))
    (hB : ∀ n x, F n x ≤ g x) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono φ ∧ IsNoise v f ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => ∫ x, |F (φ n) x - f x|) atTop (𝓝 0) := by
  obtain ⟨φ, f, hφ, hf, ht, hi⟩ := compact_noise_pointwise hv hF hg hg₂ hB
  exact ⟨φ, f, hφ, hf, ae_of_all _ ht, hi⟩

/-- Compactness for the bounded-support step of Lemma 4. -/
theorem compact_bounded_noise (hv : 0 < v) (_hD : v ≤ D) (hF : ∀ n, IsNoise v (F n))
    (hB : ∀ n, ∀ x, D < |x| → F n x = 0) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono φ ∧ IsNoise v f ∧
      (∀ x, D < |x| → f x = 0) ∧
      Tendsto (fun n => ∫ x, |F (φ n) x - f x|) atTop (𝓝 0) := by
  let C := √6 / (2 * v)
  let B := Icc (-D) D
  let g := B.indicator (fun _ => C)
  have hg : Integrable g := (continuous_const.integrableOn_Icc).integrable_indicator
    measurableSet_Icc
  have hg₂ : Integrable (fun x => g x * x ^ 2) := by
    have hc : Continuous (fun x : ℝ => C * x ^ 2) := by fun_prop
    have he : (fun x => g x * x ^ 2) = B.indicator (fun x => C * x ^ 2) := by
      funext x
      exact (indicator_mul_left B (fun _ => C) (fun x => x ^ 2)).symm
    rw [he]
    exact hc.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hb (n : ℕ) (x : ℝ) : F n x ≤ g x := by
    by_cases hx : |x| ≤ D
    · rw [show g x = C from indicator_of_mem (abs_le.mp hx) _]
      exact (hF n).density_bound hv x
    · rw [hB n x (lt_of_not_ge hx)]
      exact indicator_nonneg (fun _ _ => by unfold C; positivity) _
  obtain ⟨φ, f, hφ, hf, ht, hi⟩ := compact_noise_pointwise hv hF hg hg₂ hb
  refine ⟨φ, f, hφ, hf, ?_, hi⟩
  intro x hx
  exact tendsto_nhds_unique (ht x) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hB (φ n) x hx).symm))

end UnifBest
