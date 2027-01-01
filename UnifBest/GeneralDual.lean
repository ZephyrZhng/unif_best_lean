module

public import UnifBest.Duality
public import Mathlib.Data.EReal.Operations
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# The golden formula and dual bound for arbitrary test laws

We first disintegrate the divergence with a common input marginal into
the integral of the conditional divergences. A single jointly measurable
version of the kernel Radon–Nikodym derivative handles the absolutely
continuous case. Failure of absolute continuity gives infinity on both
sides. This also permits a singular test measure and infinite symbol costs.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace UnifBest

section Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace.CountableOrCountablyGenerated α β]
  (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η]

private theorem kernel_klDiv_eq (x : α) (h : κ x ≪ η x) :
    klDiv (κ x) (η x) = ∫⁻ y, ENNReal.ofReal (klFun ((κ.rnDeriv η x y).toReal)) ∂η x := by
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  apply lintegral_congr_ae
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
  rw [hy]

omit [IsFiniteKernel κ] [IsFiniteKernel η] in
private theorem kernel_klFun_measurable :
    Measurable (fun p : α × β => ENNReal.ofReal (klFun ((κ.rnDeriv η p.1 p.2).toReal))) :=
  (measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal

theorem measurable_kernel_klDiv : Measurable (fun x => klDiv (κ x) (η x)) := by
  classical
  let F (x : α) := ∫⁻ y, ENNReal.ofReal (klFun ((κ.rnDeriv η x y).toReal)) ∂η x
  have hm : Measurable F := (kernel_klFun_measurable κ η).lintegral_kernel_prod_right'
  have he : (fun x => klDiv (κ x) (η x)) = fun x => if κ x ≪ η x then F x else ∞ := by
    funext x
    split
    · exact kernel_klDiv_eq κ η x ‹_›
    · exact klDiv_of_not_ac ‹_›
  rw [he]
  exact Measurable.ite (Kernel.measurableSet_absolutelyContinuous κ η) hm measurable_const

/-- Conditional KL divergence with a common marginal, including the
case of a positive mass of singular conditional laws. -/
theorem klDiv_compProd_right_eq_lintegral (μ : Measure α) [IsFiniteMeasure μ] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  by_cases hac : μ ⊗ₘ κ ≪ μ ⊗ₘ η
  · rw [klDiv_eq_lintegral_klFun_of_ac hac]
    calc
      _ = ∫⁻ p, ENNReal.ofReal (klFun ((κ.rnDeriv η p.1 p.2).toReal)) ∂μ ⊗ₘ η := by
        apply lintegral_congr_ae
        filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
        rw [hp]
      _ = _ := by
        rw [Measure.lintegral_compProd (kernel_klFun_measurable κ η)]
        apply lintegral_congr_ae
        filter_upwards [hac.kernel_of_compProd] with x hx
        exact (kernel_klDiv_eq κ η x hx).symm
  · rw [klDiv_of_not_ac hac]
    symm
    by_contra hfin
    apply hac
    apply Measure.absolutelyContinuous_compProd_right_iff.mpr
    filter_upwards [ae_lt_top (measurable_kernel_klDiv κ η) hfin] with x hx
    exact (klDiv_ne_top_iff.mp hx.ne).1

end Kernel

variable (μ ν τ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure τ]

private theorem exists_shiftKernel :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ∀ x, κ x = ν.map (x + ·) := by
  let κ : Kernel ℝ ℝ := (Kernel.id ×ₖ Kernel.const ℝ ν).map (fun p => p.1 + p.2)
  refine ⟨κ, Kernel.IsMarkovKernel.map _ (by fun_prop), fun x => ?_⟩
  unfold κ
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem measurable_symbol_klDiv : Measurable (fun x => klDiv (ν.map (x + ·)) τ) := by
  obtain ⟨κ, _, hk⟩ := exists_shiftKernel ν
  simpa only [hk, Kernel.const_apply] using measurable_kernel_klDiv κ (Kernel.const ℝ τ)

/-- Golden formula in terms of the output law at each input symbol. -/
theorem golden_formula_integral :
    (∫⁻ x, klDiv (ν.map (x + ·)) τ ∂μ) = information μ ν + klDiv (outputLaw μ ν) τ := by
  obtain ⟨κ, _, hk⟩ := exists_shiftKernel ν
  have hj : jointLaw μ ν = μ ⊗ₘ κ := by
    ext1 s hs
    rw [jointLaw, Measure.map_apply (by fun_prop) hs,
        Measure.prod_apply ((show Measurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) by fun_prop) hs),
        Measure.compProd_apply hs]
    apply lintegral_congr
    intro x
    rw [hk, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl
  rw [← golden_formula, hj, ← Measure.compProd_const, klDiv_compProd_right_eq_lintegral]
  simp only [hk, Kernel.const_apply]

variable {μ ν τ} {l c : ℝ}

/-- A finite dual certificate controls the information itself, even for
noise without a density or moment assumptions. -/
theorem information_le_of_klDiv_bound (hl : 0 ≤ l) (hc : 0 ≤ c)
    (hcost : ∀ x : ℝ, klDiv (ν.map (x + ·)) τ ≤ ENNReal.ofReal (c + l * x ^ 2))
    (hi : Integrable (fun x => x ^ 2) μ) :
    information μ ν ≤ ENNReal.ofReal (c + l * (∫ x, x ^ 2 ∂μ)) := by
  have hint := (integrable_const (μ := μ) c).fun_add (hi.const_mul l)
  have hn : ∀ᵐ x ∂μ, 0 ≤ c + l * x ^ 2 :=
    ae_of_all _ fun x => add_nonneg hc (mul_nonneg hl (sq_nonneg _))
  calc
    _ ≤ information μ ν + klDiv (outputLaw μ ν) τ := le_self_add
    _ = _ := (golden_formula_integral μ ν τ).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (c + l * x ^ 2) ∂μ := lintegral_mono hcost
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hn,
        integral_add (integrable_const _) (hi.const_mul l), integral_const_mul,
        integral_const, probReal_univ, one_smul]

/-- Equation (24) as a finite certificate for an arbitrary test measure. -/
theorem penalizedCapacity_le_of_klDiv_bound (hl : 0 ≤ l) (hc : 0 ≤ c)
    (hcost : ∀ x : ℝ, klDiv (ν.map (x + ·)) τ ≤ ENNReal.ofReal (c + l * x ^ 2)) :
    penalizedCapacity l ν ≤ c := by
  apply penalizedCapacity_le
  intro μ hp hi
  apply sub_le_iff_le_add.mpr
  exact ENNReal.toReal_le_of_le_ofReal
    (add_nonneg hc (mul_nonneg hl (integral_nonneg fun _ => sq_nonneg _)))
    (information_le_of_klDiv_bound hl hc hcost hi)

private theorem le_dual_of_forall_real (ν τ : Measure ℝ) (l : ℝ) {a : EReal}
    (h : ∀ c : ℝ, 0 ≤ c →
      (∀ x : ℝ, klDiv (ν.map (x + ·)) τ ≤ ENNReal.ofReal (c + l * x ^ 2)) → a ≤ ↑c) :
    a ≤ ⨆ x : ℝ, (klDiv (ν.map (x + ·)) τ).toEReal - ↑(l * x ^ 2) := by
  let b := ⨆ x : ℝ, (klDiv (ν.map (x + ·)) τ).toEReal - ↑(l * x ^ 2)
  have hb (x : ℝ) : (klDiv (ν.map (x + ·)) τ).toEReal - ↑(l * x ^ 2) ≤ b :=
    le_iSup (fun x : ℝ => (klDiv (ν.map (x + ·)) τ).toEReal - ↑(l * x ^ 2)) x
  have hb₀ : 0 ≤ b := by
    refine le_trans ?_ (hb 0)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      EReal.coe_zero, sub_zero]
    exact EReal.coe_ennreal_nonneg _
  change a ≤ b
  by_cases htop : b = ⊤
  · rw [htop]
    exact le_top
  have he := EReal.coe_toReal htop (EReal.bot_lt_zero.trans_le hb₀).ne'
  rw [← he]
  refine h b.toReal (EReal.coe_nonneg.mp (he.symm ▸ hb₀)) fun x => ?_
  have hx := (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))).mp (hb x)
  rw [← he, ← EReal.coe_add] at hx
  simpa only [EReal.toENNReal_coe, EReal.real_coe_toENNReal] using
    EReal.toENNReal_le_toENNReal hx

/-- Equation (24) with an extended-real supremum. The test probability
law can be singular, and no bound on the symbol costs is assumed. -/
theorem penalizedCapacity_dual (ν τ : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] (hl : 0 ≤ l) :
    (penalizedCapacity l ν : EReal) ≤
      ⨆ x : ℝ, (klDiv (ν.map (x + ·)) τ).toEReal - ↑(l * x ^ 2) := by
  apply le_dual_of_forall_real
  exact fun _ hc hcost => EReal.coe_le_coe_iff.mpr
    (penalizedCapacity_le_of_klDiv_bound hl hc hcost)

/-- The same dual bound with both suprema in the extended reals.
This formulation also applies when the channel has infinite information
at some finite-power input. -/
theorem extended_penalizedCapacity_dual (ν τ : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] (hl : 0 ≤ l) :
    (⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : Integrable (fun x => x ^ 2) μ),
      (information μ ν).toEReal - ↑(l * (∫ x, x ^ 2 ∂μ))) ≤
      ⨆ x : ℝ, (klDiv (ν.map (x + ·)) τ).toEReal - ↑(l * x ^ 2) := by
  apply le_dual_of_forall_real
  intro c hc hcost
  refine iSup_le fun μ => iSup_le fun hp => iSup_le fun hi => ?_
  apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))).mpr
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (information_le_of_klDiv_bound hl hc hcost hi)
  have hn : 0 ≤ c + l * (∫ x, x ^ 2 ∂μ) :=
    add_nonneg hc (mul_nonneg hl (integral_nonneg fun _ => sq_nonneg _))
  rwa [EReal.coe_ennreal_ofReal, max_eq_left hn, EReal.coe_add] at h

end UnifBest
