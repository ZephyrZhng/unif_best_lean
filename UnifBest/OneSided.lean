module

public import UnifBest.TailParameters
import UnifBest.TriangleIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-sided second moments for Lemma 9

The mean of a further truncation of the exponential gives the expected
positive part above any threshold. Integrating these expected positive
parts controls both tails of the squared deviation from the mean.
-/

public section

open MeasureTheory Real Set Filter

namespace UnifBest

/-- The upper second moment `H₊` in the Taylor remainder. -/
@[expose] noncomputable def upperSquare (f : ℝ → ℝ) (t y : ℝ) : ℝ :=
  ∫ r in Ioo (0 : ℝ) 1, max (excessLength f (1 - t) r - 1 - y) 0 ^ 2

/-- The lower second moment `H₋` in the Taylor remainder. -/
@[expose] noncomputable def lowerSquare (f : ℝ → ℝ) (t y : ℝ) : ℝ :=
  ∫ r in Ioo (0 : ℝ) 1, max (1 - excessLength f (1 - t) r - y) 0 ^ 2

variable {f T : ℝ → ℝ} {v p t x y : ℝ}

namespace OneSided

private theorem pos_sq (h₁ : IntegrableOn T (Ioo 0 1))
    (h₂ : IntegrableOn (fun r => T r ^ 2) (Ioo 0 1)) :
    IntegrableOn (fun r => max (T r) 0 ^ 2) (Ioo 0 1) := by
  apply h₂.integrable.mono_nonneg
  · have hm := h₁.aemeasurable
    exact ((hm.max aemeasurable_const).pow_const 2).aestronglyMeasurable
  · exact ae_of_all _ fun _ => sq_nonneg _
  · exact ae_of_all _ fun r => by
      rcases le_total 0 (T r) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _

private theorem sub_sq_int (h₁ : IntegrableOn T (Ioo 0 1))
    (h₂ : IntegrableOn (fun r => T r ^ 2) (Ioo 0 1)) (a : ℝ) :
    IntegrableOn (fun r => (T r - a) ^ 2) (Ioo 0 1) := by
  simp_rw [sub_sq]
  exact (h₂.integrable.sub ((h₁.integrable.const_mul 2).mul_const a)).add (integrable_const _)

private theorem square_formula (h₁ : IntegrableOn T (Ioo 0 1))
    (h₂ : IntegrableOn (fun r => T r ^ 2) (Ioo 0 1)) :
    IntegrableOn (fun u => ∫ r in Ioo (0 : ℝ) 1, max (T r - u) 0) (Ioi (0 : ℝ)) ∧
    (∫ r in Ioo (0 : ℝ) 1, max (T r) 0 ^ 2) =
      2 * ∫ u in Ioi (0 : ℝ), ∫ r in Ioo (0 : ℝ) 1, max (T r - u) 0 := by
  let F (r u : ℝ) := max (T r - u) 0
  have hF (r : ℝ) : IntegrableOn (F r) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), F r u) = 1 / 2 * max (T r) 0 ^ 2 := by
    have h := triangle_integrable (show (0 : ℝ) < 1 / 2 by norm_num) (T r) 0
    have h' := triangle_area (show (0 : ℝ) < 1 / 2 by norm_num) (T r) 0
    norm_num at h h'
    exact ⟨h, h'⟩
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    apply (integrable_prod_iff _).mpr
    · refine ⟨ae_of_all _ fun r => (hF r).1, ?_⟩
      have hn (r u : ℝ) : ‖F r u‖ = F r u := Real.norm_of_nonneg (le_max_right _ _)
      simp only [Function.uncurry_apply_pair, hn, fun r => (hF r).2]
      exact (pos_sq h₁ h₂).integrable.const_mul _
    · exact ((h₁.integrable.aestronglyMeasurable.comp_fst.sub
        measurable_snd.aestronglyMeasurable).sup aestronglyMeasurable_const)
  refine ⟨hi.integral_prod_right, ?_⟩
  have he := integral_integral_swap hi
  simp only [fun r => (hF r).2, integral_const_mul] at he
  change _ = 2 * ∫ u in Ioi (0 : ℝ), ∫ r in Ioo (0 : ℝ) 1, F r u
  rw [← he]
  ring

private theorem cubic_exp (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ exp (-x) := by
  let g (u : ℝ) := 1 - u + u ^ 2 / 2 - u ^ 3 / 6
  have hd (u : ℝ) : HasDerivAt (fun z => exp z * g z) (-exp u * u ^ 3 / 6) u := by
    have he := (((hasDerivAt_id' u).const_sub 1).add
      ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)
    convert (hasDerivAt_exp u).mul he using 1
    dsimp [g]
    norm_num
    ring
  have hm : AntitoneOn (fun u => exp u * g u) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt)
    intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (exp_pos _).le) (by positivity)) (by norm_num)
  have hh := hm le_rfl hx hx
  rw [exp_neg, ← one_div, le_div_iff₀' (exp_pos _)]
  simpa [g] using hh

private theorem exp_decay (hp : 0 < p) (hp' : p ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max ((exp (-(p * (x + y))) - 1 + p) / p) 0 ≤
      exp (-y) * max ((exp (-(p * x)) - 1 + p) / p) 0 := by
  let g (u : ℝ) := exp (-(p * u)) - 1 + p
  have hd (u : ℝ) : HasDerivAt (fun z => exp z * g z)
      (exp u * (1 - p) * (exp (-(p * u)) - 1)) u := by
    have he := (((((hasDerivAt_id' u).const_mul p).neg.exp).sub_const 1).add_const p)
    convert (hasDerivAt_exp u).mul he using 1
    dsimp [g]
    ring
  have hm : AntitoneOn (fun u => exp u * g u) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt)
    intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hp'))
      (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.le hu'))))
  have hh := hm hx (show 0 ≤ x + y by positivity) (le_add_of_nonneg_right hy)
  dsimp only at hh
  rw [exp_add, mul_assoc] at hh
  have hle := le_of_mul_le_mul_left hh (exp_pos x)
  apply max_le _ (mul_nonneg (exp_pos _).le (le_max_right _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le)
  rw [exp_neg y, ← div_eq_inv_mul, div_right_comm, div_le_div_iff_of_pos_right hp,
    le_div_iff₀' (exp_pos _)]
  exact hle

private theorem capped {r : ℝ} (ht : 0 < t) (hf : ExponentialTail f t p)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hx' : 1 - exp (-(p * x)) ≤ p) :
    min (excessLength f (1 - t) r) x =
      truncated (p * x) r * (1 - exp (-(p * x))) / p := by
  have hp := hf.params.1
  have h1 := arrival_prob_pos (mul_pos hp hx)
  rw [truncated, div_mul_cancel₀ _ h1.ne']
  rcases hf with ⟨b, hb, he, hf⟩ | ⟨rfl, hf⟩
  · have hu : p * x ≤ b := by
      apply neg_le_neg_iff.mp
      apply exp_le_exp.mp
      linarith only [he, hx']
    rw [excessLength_truncated ht hp hb he hf hr, truncated, ← he,
      ← min_div_div_right hp.le _ (p * x), mul_div_cancel_left₀ _ hp.ne', ← min_div_div_right hp.le, min_assoc,
      min_eq_right (show x ≤ b / p from (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hu))]
  · rw [excessLength_exponential ht hf hr, one_mul, div_one]

private theorem stop_loss (ht : 0 < t) (hf : ExponentialTail f t p)
    (h₁ : IntegrableOn (excessLength f (1 - t)) (Ioo 0 1))
    (hmean : (∫ r in Ioo (0 : ℝ) 1, excessLength f (1 - t) r) = 1) (hx : 0 < x) :
    (∫ r in Ioo (0 : ℝ) 1, max (excessLength f (1 - t) r - x) 0) =
      max ((exp (-(p * x)) - 1 + p) / p) 0 := by
  have hp := hf.params.1
  rcases le_total (1 - exp (-(p * x))) p with hxe | hxe
  · have hmin : IntegrableOn (fun r => min (excessLength f (1 - t) r) x) (Ioo 0 1) :=
      h₁.integrable.inf (integrable_const x)
    have he : (∫ r in Ioo (0 : ℝ) 1, min (excessLength f (1 - t) r) x) =
        (1 - exp (-(p * x))) / p := by
      refine (setIntegral_congr_fun measurableSet_Ioo fun r hr => capped ht hf hr hx hxe).trans ?_
      rw [integral_div, integral_mul_const, truncated_mean (mul_pos hp hx), one_mul]
    have hh (u : ℝ) : max (u - x) 0 = u - min u x := by
      rcases le_total u x with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_self]
      · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
    simp_rw [hh]
    rw [integral_sub h₁ hmin, he, hmean, max_eq_left (div_nonneg (by linarith only [hxe]) hp.le)]
    field_simp
    ring
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith only [hxe]) hp.le)]
    rcases hf with ⟨b, hb, he, hf⟩ | ⟨rfl, _⟩
    · have hu : b ≤ p * x := by
        apply neg_le_neg_iff.mp
        apply exp_le_exp.mp
        linarith only [hxe, he]
      have hux : b / p ≤ x := (div_le_iff₀ hp).mpr (by simpa [mul_comm] using hu)
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      rw [excessLength_truncated ht hp hb he hf hr]
      exact max_eq_right (sub_nonpos.mpr ((truncated_le hb r).trans (by rwa [← he])))
    · linarith only [hxe, exp_pos (-(1 * x))]

private theorem lower_linear (hp : 0 < p)
    (h₁ : IntegrableOn T (Ioo 0 1)) (hmean : (∫ r in Ioo (0 : ℝ) 1, T r) = 1)
    (hx : 0 < x)
    (he : (∫ r in Ioo (0 : ℝ) 1, max (T r - x) 0) =
      max ((exp (-(p * x)) - 1 + p) / p) 0) :
    p / 2 * x ^ 2 - p ^ 2 / 6 * x ^ 3 ≤ ∫ r in Ioo (0 : ℝ) 1, max (x - T r) 0 := by
  have := level_probability
  have hi : IntegrableOn (fun r => max (T r - x) 0) (Ioo 0 1) :=
    (h₁.integrable.sub (integrable_const x)).sup (integrable_zero _ _ _)
  have hid (z : ℝ) : max (x - z) 0 = max (z - x) 0 + x - z := by
    rcases le_total x z with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  simp_rw [hid]
  rw [integral_sub (hi.integrable.fun_add (integrable_const x)) h₁,
    integral_add hi.integrable (integrable_const _), he, hmean, integral_const,
    probReal_univ, one_smul]
  have hh := cubic_exp (mul_pos hp hx).le
  have hle := le_max_left ((exp (-(p * x)) - 1 + p) / p) 0
  rw [div_le_iff₀ hp] at hle
  apply le_of_mul_le_mul_left _ hp
  linarith only [hle, hh]

private theorem lower_quad {u : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (h₁ : IntegrableOn T (Ioo 0 1)) (h₂ : IntegrableOn (fun r => T r ^ 2) (Ioo 0 1))
    (hmean : (∫ r in Ioo (0 : ℝ) 1, T r) = 1)
    (he : ∀ x : ℝ, 0 < x → (∫ r in Ioo (0 : ℝ) 1, max (T r - x) 0) =
      max ((exp (-(p * x)) - 1 + p) / p) 0) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    p / 4 * u ^ 3 ≤ ∫ r in Ioo (0 : ℝ) 1, max (u - T r) 0 ^ 2 := by
  let g (x : ℝ) := p / 2 * x ^ 2 - p ^ 2 / 6 * x ^ 3
  have hg : Continuous g := by unfold g; fun_prop
  have hval : (∫ z in (0 : ℝ)..u, g (u - z)) = p / 6 * u ^ 3 - p ^ 2 / 24 * u ^ 4 := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    unfold g
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun z : ℝ => p / 2 * z ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun z : ℝ => p ^ 2 / 6 * z ^ 3).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    norm_num
    ring
  have hs : IntegrableOn (fun r => (u - T r) ^ 2) (Ioo 0 1) := by
    simp_rw [show ∀ r, (u - T r) ^ 2 = (T r - u) ^ 2 by intro r; ring]
    exact sub_sq_int h₁ h₂ u
  obtain ⟨hi, hh⟩ := square_formula (T := fun r => u - T r)
    ((integrable_const u).sub h₁) hs
  rw [hh]
  have hpu : p * u ≤ 1 := (mul_le_of_le_one_right hp.le hu').trans hp'
  calc
    _ ≤ 2 * ∫ z in (0 : ℝ)..u, g (u - z) := by
      rw [hval]
      linarith only [mul_nonneg (by positivity : 0 ≤ p * u ^ 3) (sub_nonneg.mpr hpu)]
    _ ≤ 2 * ∫ z in (0 : ℝ)..u, ∫ r in Ioo (0 : ℝ) 1, max (u - T r - z) 0 := by
      apply mul_le_mul_of_nonneg_left _ two_pos.le
      apply intervalIntegral.integral_mono_on_of_le_Ioo hu
        ((hg.comp (continuous_const.sub continuous_id')).intervalIntegrable _ _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr (hi.mono_set Ioc_subset_Ioi_self))
      intro z hz
      have hz' := sub_pos.mpr hz.2
      simp_rw [show ∀ r, u - T r - z = u - z - T r by intro r; ring]
      exact lower_linear hp h₁ hmean hz' (he _ hz')
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hu]
      apply mul_le_mul_of_nonneg_left _ two_pos.le
      exact setIntegral_mono_set hi (ae_of_all _ fun _ =>
        integral_nonneg fun _ => le_max_right _ _) (Eventually.of_forall Ioc_subset_Ioi_self)

private theorem upper_decay (hp : 0 < p) (hp' : p ≤ 1)
    (h₁ : IntegrableOn T (Ioo 0 1)) (h₂ : IntegrableOn (fun r => T r ^ 2) (Ioo 0 1))
    (he : ∀ x : ℝ, 0 < x → (∫ r in Ioo (0 : ℝ) 1, max (T r - x) 0) =
      max ((exp (-(p * x)) - 1 + p) / p) 0) (hy : 0 ≤ y) :
    (∫ r in Ioo (0 : ℝ) 1, max (T r - 1 - y) 0 ^ 2) ≤
      exp (-y) * (∫ r in Ioo (0 : ℝ) 1, max (T r - 1) 0 ^ 2) := by
  have hu (a : ℝ) := square_formula (T := fun r => T r - a)
    (h₁.integrable.sub (integrable_const a)) (sub_sq_int h₁ h₂ a)
  simp_rw [show ∀ r, T r - 1 - y = T r - (1 + y) by intro r; ring]
  rw [(hu _).2, (hu _).2, mul_left_comm (exp (-y)), ← integral_const_mul (exp (-y))]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply setIntegral_mono_on (hu _).1 ((hu _).1.integrable.const_mul _) measurableSet_Ioi
  intro z hz
  have hz' : 0 < 1 + z := add_pos one_pos hz
  simp_rw [show ∀ r, T r - (1 + y) - z = T r - (1 + z + y) by intro r; ring,
    show ∀ r, T r - 1 - z = T r - (1 + z) by intro r; ring]
  rw [he _ (by positivity), he _ hz']
  exact exp_decay hp hp' hz'.le hy

private theorem central_split (h₁ : IntegrableOn T (Ioo 0 1))
    (h₂ : IntegrableOn (fun r => T r ^ 2) (Ioo 0 1))
    (hmean : (∫ r in Ioo (0 : ℝ) 1, T r) = 1) :
    (∫ r in Ioo (0 : ℝ) 1, max (T r - 1) 0 ^ 2) +
      (∫ r in Ioo (0 : ℝ) 1, max (1 - T r) 0 ^ 2) = (∫ r in Ioo (0 : ℝ) 1, T r ^ 2) - 1 := by
  have := level_probability
  have hi : IntegrableOn (fun r => (1 - T r) ^ 2) (Ioo 0 1) := by
    simp_rw [show ∀ r, (1 - T r) ^ 2 = (T r - 1) ^ 2 by intro r; ring]
    exact sub_sq_int h₁ h₂ 1
  have hh (x : ℝ) : max (x - 1) 0 ^ 2 + max (1 - x) 0 ^ 2 = x ^ 2 - 2 * x + 1 := by
    rcases le_total x 1 with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  rw [← integral_add (pos_sq (T := fun r => T r - 1)
      (h₁.integrable.sub (integrable_const _)) (sub_sq_int h₁ h₂ _))
    (pos_sq (T := fun r => 1 - T r) ((integrable_const _).sub h₁) hi)]
  simp_rw [hh]
  have hs : IntegrableOn (fun r => T r ^ 2 - 2 * T r) (Ioo 0 1) :=
    h₂.integrable.sub (h₁.integrable.const_mul 2)
  rw [integral_add hs (integrable_const _),
    integral_sub h₂ (h₁.integrable.const_mul 2), integral_const_mul, hmean,
    integral_const, probReal_univ, one_smul]
  ring

private theorem variance_le (h : IsNoise v f) (ht : 0 < t) (ht' : t ≤ 1)
    (hhalf : f 0 = 1 / 2) (hf : ExponentialTail f t p) : excessVariance f t ≤ p := by
  have ha := sub_nonneg.mpr ht'
  have ha' := sub_lt_self (1 : ℝ) ht
  have hfa := hf.plateau ht hhalf
  have hs : 0 < tail f (1 - t) := by linarith [h.plateau_mass hhalf ha hfa]
  obtain ⟨hr, hr', _⟩ := h.tail_initial ha hs
  have hrate := (h.exponential_rate hhalf ha ha' hfa hf.params.1 hf.params.2
    (by rw [sub_sub_cancel]; exact hf.on_support)).2.1
  have hpow := convexOn_exp.2 (mem_univ (log 2)) (mem_univ 0)
    hr (sub_nonneg.mpr hr') (by ring)
  simp only [smul_eq_mul, exp_log two_pos, exp_zero, mul_zero, add_zero, mul_one,
    mul_comm (tailEntropy f _), ← Real.rpow_def_of_pos two_pos] at hpow
  unfold excessVariance
  linarith only [hpow, hrate, (h.excessLength_moments hhalf ha ha' hfa).2.1]

end OneSided

open OneSided in
/-- Both estimates on the one-sided second moments in Lemma 9. They
hold for the full range of the tail mass, including unbounded support. -/
theorem IsNoise.one_sided_bounds (h : IsNoise v f) (ht : 0 < t) (ht' : t ≤ 1)
    (hhalf : f 0 = 1 / 2) (hf : ExponentialTail f t p) (hy : 0 ≤ y) :
    upperSquare f t y ≤ 3 / 4 * excessVariance f t * exp (-y) ∧
    1 / 4 * excessVariance f t * max (1 - y) 0 ^ 3 ≤ lowerSquare f t y := by
  have ha := sub_nonneg.mpr ht'
  have ha' := sub_lt_self (1 : ℝ) ht
  have hfa := hf.plateau ht hhalf
  have h₁ : IntegrableOn (excessLength f (1 - t)) (Ioo 0 1) := by
    simpa using h.integrable_excessLength_pow hhalf ha ha' hfa (k := 0) (by decide)
  have h₂ := h.integrable_excessLength_pow hhalf ha ha' hfa (k := 1) (by decide)
  have hmean := (h.excessLength_moments hhalf ha ha' hfa).1
  have he := fun x => stop_loss (x := x) ht hf h₁ hmean
  have hd := variance_le h ht ht' hhalf hf
  have lower (z : ℝ) (hz : 0 ≤ z) :
      1 / 4 * excessVariance f t * max (1 - z) 0 ^ 3 ≤ lowerSquare f t z := by
    rcases le_total z 1 with hle | hle
    · rw [max_eq_left (sub_nonneg.mpr hle)]
      unfold lowerSquare
      simp_rw [show ∀ r, 1 - excessLength f (1 - t) r - z = 1 - z - excessLength f (1 - t) r by
        intro r; ring]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hd])
        (pow_nonneg (sub_nonneg.mpr hle) _)) (lower_quad hf.params.1 hf.params.2 h₁ h₂
          hmean he (sub_nonneg.mpr hle) (sub_le_self _ hz))
    · rw [max_eq_right (sub_nonpos.mpr hle), zero_pow (by decide : 3 ≠ 0), mul_zero]
      exact integral_nonneg fun _ => sq_nonneg _
  refine ⟨?_, lower y hy⟩
  have h0 := lower 0 le_rfl
  simp only [lowerSquare, sub_zero, max_eq_left zero_le_one, one_pow, mul_one] at h0
  have hsum := central_split h₁ h₂ hmean
  refine (upper_decay hf.params.1 hf.params.2 h₁ h₂ he hy).trans ?_
  rw [mul_comm _ (exp (-y))]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold excessVariance at *
  linarith only [h0, hsum]

end UnifBest
