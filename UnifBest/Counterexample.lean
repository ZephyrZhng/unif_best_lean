module

public import UnifBest.Examples

/-!
# Why moment interpolation stops at order two

For the plateau with exponential tails after (22), retain the first two
terms of the translated tail moment by Bernoulli's inequality. The resulting
lower bound suffices for the paper's derivative comparison at one. This
avoids differentiating an integral with a moving endpoint.
-/

public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace UnifBest

variable {t : ℝ}

/-- The family following equation (22). The central plateau has half-width
`1 - t`, and each exponential tail has mass `t / 2`. -/
@[expose] noncomputable def plateauDensity (t z : ℝ) : ℝ :=
  exp (-(max (|z| - (1 - t)) 0) / t) / 2

namespace Plateau

private noncomputable def g (t x : ℝ) : ℝ :=
  exp (-(max (x - (1 - t)) 0) / t)

private theorem g_pos (t x : ℝ) : 0 < g t x := exp_pos _

private theorem shifted (t : ℝ) (x : ℝ) (hx : 0 ≤ x) :
    g t (x + (1 - t)) = exp (-x / t) := by
  simp only [g, add_sub_cancel_right, max_eq_left hx]

private theorem g_constant (t : ℝ) {x : ℝ} (hx : x ≤ 1 - t) : g t x = 1 := by
  simp [g, max_eq_right (sub_nonpos.mpr hx)]

private theorem measurable (t : ℝ) : Measurable (plateauDensity t) := by
  unfold plateauDensity
  fun_prop

private theorem moment (t : ℝ) (k : ℕ) :
    absMoment (plateauDensity t) k = ∫ x in Ioi (0 : ℝ), x ^ k * g t x := by
  rw [absMoment, law, integral_withDensity_eq_integral_toReal_smul (measurable t).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h : (fun z => (ENNReal.ofReal (plateauDensity t z)).toReal • |z| ^ k) =
      (fun z : ℝ => (|z| ^ k * g t |z|) / 2) := by
    funext z
    have hpos : 0 ≤ plateauDensity t z := (div_pos (exp_pos _) two_pos).le
    rw [ENNReal.toReal_ofReal hpos, smul_eq_mul]
    unfold plateauDensity g
    ring
  rw [h, integral_div, integral_comp_abs (f := fun z => z ^ k * g t z)]
  ring

private theorem gamma_integral (ht : 0 < t) (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), x ^ k * exp (-x / t)) = t ^ (k + 1) * k.factorial := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (k : ℝ) + 1 by positivity) (inv_pos.mpr ht)
  rw [one_div, inv_inv, Gamma_nat_eq_factorial, ← Nat.cast_succ, rpow_natCast] at h
  simp only [Nat.cast_succ, add_sub_cancel_right, rpow_natCast, ← div_eq_inv_mul, ← neg_div] at h
  exact h

private theorem gamma_integrable (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * exp (-x / t)) (Ioi 0) := by
  by_contra h
  have hh := gamma_integral ht k
  rw [integral_undef h] at hh
  have hk : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact (show 0 < t ^ (k + 1) * (k.factorial : ℝ) by positivity).ne hh

private theorem moment_integrable (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * g t x) (Ioi 0) := by
  have hi := (gamma_integrable ht k).const_mul (exp ((1 - t) / t))
  refine Integrable.mono' hi (by unfold g; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := le_of_lt (mem_Ioi.mp hx)
  change ‖x ^ k * g t x‖ ≤ exp ((1 - t) / t) * (x ^ k * exp (-x / t))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx' _) (g_pos _ _).le),
    mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx' _)
  rw [g, exp_le_exp, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [le_max_left (x - (1 - t)) 0]) ht.le

private theorem shift_map (a : ℝ) :
    MeasurePreserving (fun x : ℝ => x + a) (volume.restrict (Ioi 0)) (volume.restrict (Ioi a)) := by
  simpa only [preimage_add_const_Ioi, sub_self] using
    (measurePreserving_add_right (volume : Measure ℝ) a).restrict_preimage
      (measurableSet_Ioi (a := a))

private theorem shift_integral (a : ℝ) (f : ℝ → ℝ) :
    (∫ x in Ioi a, f x) = ∫ x in Ioi (0 : ℝ), f (x + a) :=
  ((shift_map a).integral_comp (MeasurableEquiv.addRight a).measurableEmbedding f).symm

private theorem normalized (ht : 0 < t) (ht' : t ≤ 1) :
    IsProbabilityMeasure (law (plateauDensity t)) := by
  have hi := moment_integrable ht 0
  simp only [pow_zero, one_mul] at hi
  have hm := moment t 0
  simp only [absMoment, pow_zero, one_mul, integral_const, smul_eq_mul, mul_one] at hm
  have ha := sub_nonneg.mpr ht'
  rw [← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ha)),
    shift_integral] at hm
  have h₀ : (∫ x in (0 : ℝ)..(1 - t), g t x) = 1 - t := by
    have he : EqOn (g t) (fun _ => 1) (uIcc 0 (1 - t)) := by
      rw [uIcc_of_le ha]
      exact fun x hx => g_constant t hx.2
    rw [intervalIntegral.integral_congr he]
    simp
  have h₁ : (∫ x in Ioi (0 : ℝ), g t (x + (1 - t))) = t := by
    rw [setIntegral_congr_fun (g := fun x => exp (-x / t)) measurableSet_Ioi
      (fun x hx => shifted t x (le_of_lt hx))]
    simpa using gamma_integral ht 0
  apply isProbabilityMeasure_iff_real.mpr
  rw [hm, h₀, h₁, sub_add_cancel]

/-- The leading two terms of the translated tail moment give a lower bound
with exactly the same value and left derivative at one as the full moment. -/
theorem moment_lower (ht : 0 < t) (ht' : t ≤ 1) (k : ℕ) :
    ((k + 1).factorial : ℝ) * t ^ (k + 1) ≤ absMoment (plateauDensity t) (k + 1) := by
  have ha := sub_nonneg.mpr ht'
  have hi := moment_integrable ht (k + 1)
  have htai := hi.mono_set (Ioi_subset_Ioi ha)
  have hshift := ((shift_map (1 - t)).integrable_comp htai.aestronglyMeasurable).mpr htai
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun x => x ^ (k + 1) * g t x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (pow_nonneg (le_of_lt hx) _) (g_pos _ _).le
  rw [moment]
  refine le_trans ?_ (setIntegral_mono_set (s := Ioi (1 - t)) hi hp
    (Eventually.of_forall fun _ hx => Ioi_subset_Ioi ha hx))
  rw [shift_integral]
  have hj := (gamma_integrable ht (k + 1)).add
    ((gamma_integrable ht k).const_mul (((k : ℝ) + 1) * (1 - t)))
  refine le_trans ?_ (setIntegral_mono_on hj hshift measurableSet_Ioi ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (gamma_integrable ht (k + 1))
      ((gamma_integrable ht k).const_mul (((k : ℝ) + 1) * (1 - t))), integral_const_mul,
      gamma_integral ht, gamma_integral ht, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    exact le_of_eq (by ring)
  · intro x hx
    have hx' : 0 ≤ x := le_of_lt hx
    simp only [Pi.add_apply, shifted t x hx']
    have hpow := pow_add_mul_le_add_pow hx' (show 0 ≤ 2 * x + (1 - t) by positivity) (k + 1)
    rw [Nat.add_sub_cancel, Nat.cast_succ] at hpow
    linarith only [mul_le_mul_of_nonneg_right hpow (exp_pos (-x / t)).le]

/-- The second moment is finite and positive. We take its square root
after multiplying by three to specify the noise parameter. -/
theorem isNoise (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ v : ℝ, 0 < v ∧ IsNoise v (plateauDensity t) := by
  have hm : 0 < absMoment (plateauDensity t) 2 :=
    lt_of_lt_of_le (by norm_num [Nat.factorial]; positivity) (moment_lower ht ht' 1)
  have hj : 0 < ∫ z : ℝ, z ^ 2 ∂law (plateauDensity t) := by
    simpa only [absMoment, sq_abs] using hm
  refine ⟨√(3 * absMoment (plateauDensity t) 2), by positivity,
    measurable t, fun z => (div_pos (exp_pos _) two_pos).le, normalized ht ht', ?_, ?_, ?_, ?_⟩
  · intro z
    simp [plateauDensity]
  · have hs : {z | 0 < plateauDensity t z} = univ :=
      eq_univ_of_forall fun _ => div_pos (exp_pos _) two_pos
    rw [hs]
    have hc := ((convexOn_norm (E := ℝ) convex_univ).sub
      (concaveOn_const (1 - t) convex_univ)).sup (convexOn_const 0 convex_univ)
    refine ((hc.neg.smul (inv_pos.mpr ht).le).sub (convexOn_const (log 2) convex_univ)).congr ?_
    intro z _
    simp only [plateauDensity, log_div (exp_pos _).ne' (by norm_num : (2 : ℝ) ≠ 0),
      log_exp, Pi.sub_apply, Pi.neg_apply, Pi.sup_apply, norm_eq_abs, smul_eq_mul]
    rw [div_eq_inv_mul]
  · by_contra h
    exact hj.ne' (integral_undef h)
  · rw [sq_sqrt (by positivity)]
    simp only [absMoment, sq_abs]
    ring

theorem scale_eq (ht : 0 < t) (ht' : t ≤ 1) : scale (plateauDensity t) = 1 := by
  obtain ⟨_, _, h⟩ := isNoise ht ht'
  have hzero : plateauDensity t 0 = 1 / 2 := by
    change g t |0| / 2 = _
    rw [abs_zero, g_constant t (sub_nonneg.mpr ht')]
  rw [h.scale_eq, hzero]
  norm_num

theorem entropy_eq (ht : 0 < t) (ht' : t ≤ 1) :
    entropy (plateauDensity t) = log 2 + t := by
  obtain ⟨_, _, h⟩ := isNoise ht ht'
  let F := fun z => plateauDensity t z * log (plateauDensity t z)
  have hi : Integrable F := h.integrable_entropy
  have ha := sub_nonneg.mpr ht'
  have h₀ : (∫ x in (0 : ℝ)..(1 - t), F x) = (1 - t) * (-(log 2) / 2) := by
    have he : EqOn F (fun _ => -(log 2) / 2) (uIcc 0 (1 - t)) := by
      rw [uIcc_of_le ha]
      intro x hx
      change g t |x| / 2 * log (g t |x| / 2) = _
      rw [abs_of_nonneg hx.1, g_constant t hx.2, one_div, log_inv]
      ring
    rw [intervalIntegral.integral_congr he]
    simp
    ring
  have h₁ : (∫ x in Ioi (0 : ℝ), F (x + (1 - t))) =
      -(t / 2) * (1 + log 2) := by
    have he : EqOn (fun x => F (x + (1 - t)))
        (fun x => (-(1 / (2 * t))) * (x ^ 1 * exp (-x / t)) +
          (-(log 2) / 2) * (x ^ 0 * exp (-x / t))) (Ioi 0) := by
      intro x hx
      have hx' : 0 ≤ x := le_of_lt hx
      change g t |x + (1 - t)| / 2 * log (g t |x + (1 - t)| / 2) = _
      rw [abs_of_nonneg (add_nonneg hx' ha), shifted t x hx',
        log_div (exp_pos _).ne' (by norm_num), log_exp]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_add
      ((gamma_integrable ht 1).const_mul _) ((gamma_integrable ht 0).const_mul _),
      integral_const_mul, integral_const_mul, gamma_integral ht, gamma_integral ht]
    norm_num [Nat.factorial]
    field_simp
    ring
  have hh : (∫ x in Ioi (0 : ℝ), F x) = -entropy (plateauDensity t) / 2 := h.entropy_Ioi
  rw [← intervalIntegral.integral_interval_add_Ioi hi.integrableOn
    (hi.integrableOn (s := Ioi (1 - t))), h₀, shift_integral, h₁] at hh
  linarith only [hh]

private theorem exp_one_bound : exp 1 < 11 / 4 := by
  have h := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 5) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

/-- The sign of the logarithmic coefficient in the derivative comparison
reverses for every integer order starting at three. -/
theorem lt_log_factorial {k : ℕ} (hk : 3 ≤ k) : (k : ℝ) < log (k + 1).factorial := by
  induction k, hk using Nat.le_induction with
  | base =>
    apply (lt_log_iff_exp_lt (by positivity)).mpr
    have h := pow_lt_pow_left₀ exp_one_bound (exp_pos _).le (by decide : (3 : ℕ) ≠ 0)
    rw [← exp_natCast_mul, mul_one] at h
    exact h.trans (by norm_num [Nat.factorial])
  | succ k hk ih =>
    have hpos : 0 < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h₁ : 1 < log (↑(k + 1 + 1) : ℝ) := by
      apply (lt_log_iff_exp_lt (by positivity)).mpr
      have h₃ : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast
      linarith only [h₃, exp_one_bound]
    rw [Nat.factorial_succ (k + 1), Nat.cast_mul, log_mul (by positivity) hpos.ne',
      Nat.cast_succ k]
    linarith only [ih, h₁]

private theorem eventually_compare {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ t : ℝ in 𝓝[<] 1,
      exp (t * log (k + 1).factorial) < ((k + 1).factorial : ℝ) * t ^ k := by
  let b : ℝ := (k + 1).factorial
  have hb : 0 < b := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf : HasDerivAt (fun t : ℝ => b * t ^ k) (b * (k : ℝ)) 1 := by
    simpa using (hasDerivAt_pow k (1 : ℝ)).const_mul b
  have hg : HasDerivAt (fun t : ℝ => exp (t * log b)) (b * log b) 1 := by
    simpa [exp_log hb] using ((hasDerivAt_id' (1 : ℝ)).mul_const (log b)).exp
  have hlt := hf.tendsto_slope.eventually_lt hg.tendsto_slope
    (mul_lt_mul_of_pos_left (lt_log_factorial hk) hb)
  filter_upwards [hlt.filter_mono (nhdsLT_le_nhdsNE _), self_mem_nhdsWithin] with t h ht
  have ht' : t - 1 < 0 := sub_neg.mpr ht
  simp only [slope_def_field, one_pow, mul_one, one_mul, exp_log hb] at h
  rw [div_lt_iff_of_neg ht', div_mul_cancel₀ _ ht'.ne] at h
  exact (sub_lt_sub_iff_right _).mp h

theorem counterexample_eventually {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 ∧
      (∃ v : ℝ, 0 < v ∧ IsNoise v (plateauDensity t)) ∧
      interpolatedMoment (plateauDensity t) k < absMoment (plateauDensity t) k := by
  filter_upwards [eventually_compare hk, self_mem_nhdsWithin,
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with t h ht' ht
  have h1 : t < 1 := ht'
  refine ⟨ht, h1, isNoise ht h1.le, ?_⟩
  obtain ⟨v, _, hf⟩ := isNoise ht h1.le
  rw [interpolatedMoment_eq hf.scale_pos, minEntropy_eq_log_two_mul_scale,
    scale_eq ht h1.le, entropy_eq ht h1.le, one_pow, one_mul, mul_one, add_sub_cancel_left]
  cases k with
  | zero => omega
  | succ j =>
    refine lt_of_lt_of_le ?_ (moment_lower ht h1.le j)
    rw [div_lt_iff₀ (by positivity)]
    rw [Nat.factorial_succ (j + 1), Nat.cast_mul, Nat.cast_succ (j + 1)] at h ⊢
    exact h.trans_eq (by ring)

/-- For every higher order there is an admissible symmetric log-concave
noise with finite moment strictly exceeding the proposed interpolant. -/
theorem counterexample {k : ℕ} (hk : 3 ≤ k) :
    ∃ (v : ℝ) (f : ℝ → ℝ), 0 < v ∧ IsNoise v f ∧
      Integrable (fun z : ℝ => |z| ^ k) (law f) ∧ interpolatedMoment f k < absMoment f k := by
  obtain ⟨t, ht, h1, ⟨v, hv, hf⟩, hlt⟩ := (counterexample_eventually hk).exists
  refine ⟨v, plateauDensity t, hv, hf, ?_, hlt⟩
  by_contra h
  have hp : 0 < interpolatedMoment (plateauDensity t) k := by
    rw [interpolatedMoment_eq hf.scale_pos, scale_eq ht h1.le]
    positivity
  rw [absMoment, integral_undef h] at hlt
  exact (not_lt_of_ge hp.le) hlt

end Plateau

end UnifBest
