module

public import UnifBest.NoiseDistance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.Monotone

/-!
# Removing the support restriction in Lemma 4

We condition the density on symmetric intervals and then dilate it to
restore its second moment. Both normalization factors tend to one.
The densities converge at all continuity points, which gives convergence
in the integral of the absolute difference.
-/

public section

open MeasureTheory Real Filter Set
open scoped Topology ENNReal

namespace UnifBest

variable {f : ℝ → ℝ} {v R d m q : ℝ}

/-- An even unimodal density has at most countably many discontinuities
on each open half-line. -/
theorem IsNoise.ae_continuousAt (h : IsNoise v f) :
    ∀ᵐ x ∂volume, ContinuousAt f x := by
  have he : ∀ᵐ x ∂volume, 0 < x → ContinuousAt f x := by
    have he' : ∀ᵐ x ∂volume, x ∉ {x | x ∈ Ici 0 ∧ ¬ContinuousWithinAt f (Ici 0) x} :=
      (ae_iff.mpr (by simpa using h.antitoneOn.countable_not_continuousWithinAt.measure_zero volume))
    filter_upwards [he'] with x hx hp
    have hc : ContinuousWithinAt f (Ici 0) x := by
      by_contra hnc
      exact hx ⟨hp.le, hnc⟩
    exact hc.continuousAt (Ici_mem_nhds hp)
  filter_upwards [he, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae he]
    with x hx hmx
  rcases lt_trichotomy 0 x with hp | rfl | hn
  · exact hx hp
  · exact h.continuousAt_zero
  · have hc := (hmx (neg_pos.mpr hn)).comp (continuousAt_id.neg (x := x))
    simpa only [Function.comp_def, id_eq, ← h.symmetric] using hc

namespace Truncation

private noncomputable def cut (f : ℝ → ℝ) (R : ℝ) : ℝ → ℝ :=
  (Icc (-R) R).indicator f

private noncomputable def restore (f : ℝ → ℝ) (R m d x : ℝ) : ℝ :=
  cut f R (x / d) / (m * d)

private theorem cut_pos {x : ℝ} :
    0 < cut f R x ↔ x ∈ Icc (-R) R ∧ 0 < f x := by
  by_cases hx : x ∈ Icc (-R) R <;> simp [cut, hx]

private theorem cut_symm (h : IsNoise v f) (R x : ℝ) : cut f R x = cut f R (-x) := by
  simp only [cut, indicator, mem_Icc, ← abs_le, abs_neg, ← h.symmetric x]

private theorem restore_pos (hm : 0 < m) (hd : 0 < d) (x : ℝ) :
    0 < restore f R m d x ↔ x / d ∈ Icc (-R) R ∧ 0 < f (x / d) := by
  rw [restore, div_pos_iff_of_pos_right (mul_pos hm hd), cut_pos]

private theorem restore_concave (h : IsNoise v f) (R : ℝ) (hm : 0 < m) (hd : 0 < d) :
    ConcaveOn ℝ {x | 0 < restore f R m d x} (fun x => log (restore f R m d x)) := by
  let S := {x | 0 < restore f R m d x}
  have hcv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hxi, hxf⟩ := (restore_pos hm hd _).mp hx
    obtain ⟨hyi, hyf⟩ := (restore_pos hm hd _).mp hy
    apply (restore_pos hm hd _).mpr
    rw [add_div, smul_div_assoc, smul_div_assoc]
    exact ⟨convex_Icc _ _ hxi hyi ha hb hab, h.logConcave.1 hxf hyf ha hb hab⟩
  have hlog (x : ℝ) (hx : x ∈ S) :
      log (restore f R m d x) = log (f (x / d)) - log (m * d) := by
    obtain ⟨hxi, hxf⟩ := (restore_pos hm hd _).mp hx
    rw [restore, cut, indicator_of_mem hxi, log_div hxf.ne' (mul_pos hm hd).ne']
  refine ⟨hcv, ?_⟩
  intro x hx y hy a b ha hb hab
  have hle := h.logConcave.2 ((restore_pos hm hd _).mp hx).2
    ((restore_pos hm hd _).mp hy).2 ha hb hab
  dsimp only
  rw [hlog _ hx, hlog _ hy, hlog _ (hcv hx hy ha hb hab), add_div,
    smul_div_assoc, smul_div_assoc]
  simp only [smul_eq_mul] at hle ⊢
  linarith only [hle, congrArg (fun z => z * log (m * d)) hab]

private theorem restore_integral (hM : (∫ x, cut f R x) = m) (hm : 0 < m) (hd : 0 < d) :
    (∫ x, restore f R m d x) = 1 := by
  unfold restore
  rw [integral_div, Measure.integral_comp_div, abs_of_pos hd, smul_eq_mul, hM]
  field_simp

private theorem restore_second (hQ : (∫ x, cut f R x * x ^ 2) = q) (hm : 0 < m) (hd : 0 < d) :
    (∫ x, restore f R m d x * x ^ 2) = d ^ 2 * q / m := by
  have he (x : ℝ) : restore f R m d x * x ^ 2 =
      (cut f R (x / d) * (x / d) ^ 2) * (d / m) := by unfold restore; field_simp
  simp_rw [he]
  rw [integral_mul_const, Measure.integral_comp_div (fun y => cut f R y * y ^ 2),
    abs_of_pos hd, smul_eq_mul, hQ]
  ring

private theorem restore_noise (h : IsNoise v f) (hv : 0 < v) (hm : 0 < m) (hd : 0 < d)
    (hM : (∫ x, cut f R x) = m)
    (hQ : (∫ x, cut f R x * x ^ 2) = q) (he : d ^ 2 * q / m = v ^ 2 / 3) :
    IsNoise v (restore f R m d) := by
  have hn (x : ℝ) : 0 ≤ restore f R m d x := by
    apply div_nonneg _ (mul_pos hm hd).le
    exact indicator_nonneg (fun y _ => h.nonneg y) _
  have hmeas : Measurable (restore f R m d) :=
    ((h.measurable.indicator measurableSet_Icc).comp
      (measurable_id'.div_const d)).div_const (m * d)
  have h₁ := restore_integral hM hm hd
  have hi : Integrable (restore f R m d) := by
    by_contra hi
    rw [integral_undef hi] at h₁
    exact zero_ne_one h₁
  have h₂ : (∫ x, x ^ 2 ∂law (restore f R m d)) = v ^ 2 / 3 := by
    rw [law, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
    exact (restore_second hQ hm hd).trans he
  refine ⟨hmeas, hn, ?_, ?_, restore_concave h R hm hd, ?_, h₂⟩
  · constructor
    rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn), h₁, ENNReal.ofReal_one]
  · intro x
    rw [restore, restore, neg_div, ← cut_symm h]
  · by_contra hi₂
    rw [integral_undef hi₂] at h₂
    exact (show 0 < v ^ 2 / 3 by positivity).ne h₂

private theorem restore_bounded (R m : ℝ) (hd : 0 < d) :
    ∃ D : ℝ, v ≤ D ∧ ∀ x : ℝ, D < |x| → restore f R m d x = 0 := by
  refine ⟨max v (R * d), le_max_left _ _, fun x hx => ?_⟩
  have hlt : R < |x / d| := by
    rw [abs_div, abs_of_pos hd, lt_div_iff₀ hd]
    exact (le_max_right _ _).trans_lt hx
  rw [restore, cut, indicator_of_notMem (mt abs_le.mpr hlt.not_ge), zero_div]

private theorem tendsto_cut (hi : Integrable f) :
    Tendsto (fun n : ℕ => ∫ x, cut f n x) atTop (𝓝 (∫ x, f x)) := by
  let s (n : ℕ) := Icc (-(n : ℝ)) n
  have hm : Monotone s := by
    intro i j hij
    exact Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hij)) (Nat.cast_le.mpr hij)
  have hu : ⋃ n, s n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn.le⟩
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hm hi.integrableOn
  rw [hu, setIntegral_univ] at ht
  simp only [cut, integral_indicator measurableSet_Icc]
  exact ht

private theorem tendsto_cut_second (h : IsNoise v f) :
    Tendsto (fun n : ℕ => ∫ x, cut f n x * x ^ 2) atTop (𝓝 (v ^ 2 / 3)) := by
  have ht := tendsto_cut (h.integrable_mul_iff.mpr h.finitePower)
  rw [h.integral_mul, h.secondMoment] at ht
  simpa only [cut, indicator_mul_left] using ht

private theorem tendsto_restore {m d : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 1))
    (hd : Tendsto d atTop (𝓝 1)) {x : ℝ} (hx : ContinuousAt f x) :
    Tendsto (fun n : ℕ => restore f n (m n) (d n) x) atTop (𝓝 (f x)) := by
  have hx' : Tendsto (fun n => x / d n) atTop (𝓝 x) := by
    have hh := (tendsto_const_nhds (x := x)).div hd one_ne_zero
    rw [div_one] at hh
    exact hh
  have hh := (hx.tendsto.comp hx').div (hm.mul hd) (by norm_num)
  rw [mul_one, div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hx'.abs.eventually_lt_const (lt_add_one _),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (|x| + 1))]
    with n h₁ h₂
  simp only [Pi.div_apply, Function.comp_apply, restore, cut,
    indicator_of_mem (show x / d n ∈ Icc (-(n : ℝ)) n from abs_le.mp (h₁.trans h₂).le)]

end Truncation

open Truncation in
/-- Every symmetric log-concave noise law admits compactly supported
approximations with exactly the same second moment. -/
theorem IsNoise.approximate_bounded (h : IsNoise v f) (hv : 0 < v) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, IsNoise v (F n)) ∧
      (∀ n, ∃ D : ℝ, v ≤ D ∧ ∀ x : ℝ, D < |x| → F n x = 0) ∧
      Tendsto (fun n => ∫ x, |F n x - f x|) atTop (𝓝 0) := by
  let m (n : ℕ) := ∫ x, cut f n x
  let q (n : ℕ) := ∫ x, cut f n x * x ^ 2
  let d (n : ℕ) := √((v ^ 2 / 3) * m n / q n)
  have h₂ : 0 < v ^ 2 / 3 := by positivity
  have hm : Tendsto m atTop (𝓝 1) := by
    simpa only [h.integral] using tendsto_cut h.integrable
  have hq : Tendsto q atTop (𝓝 (v ^ 2 / 3)) := tendsto_cut_second h
  have hd : Tendsto d atTop (𝓝 1) := by
    have hh := (((tendsto_const_nhds (x := v ^ 2 / 3)).mul hm).div hq h₂.ne').sqrt
    rw [mul_one, div_self h₂.ne', sqrt_one] at hh
    exact hh
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hm.eventually_const_lt one_pos).and
    (hq.eventually_const_lt h₂))
  have hp (n : ℕ) : 0 < m (n + N) ∧ 0 < q (n + N) ∧ 0 < d (n + N) := by
    obtain ⟨h₁, h₂⟩ := hN (n + N) (Nat.le_add_left _ _)
    exact ⟨h₁, h₂, sqrt_pos.mpr (by positivity)⟩
  let F (n : ℕ) := restore f (n + N : ℕ) (m (n + N)) (d (n + N))
  have hi (n : ℕ) : IsNoise v (F n) := by
    obtain ⟨h₁, hq', hd'⟩ := hp n
    apply restore_noise h hv h₁ hd' rfl (q := q (n + N)) rfl
    unfold d
    rw [sq_sqrt (by positivity)]
    field_simp
  refine ⟨F, hi, fun n => restore_bounded _ _ (hp n).2.2, ?_⟩
  apply h.tendsto_integral_abs_sub (Eventually.of_forall hi)
  filter_upwards [h.ae_continuousAt] with x hx
  exact (tendsto_restore hm hd hx).comp (tendsto_add_atTop_nat N)

end UnifBest
