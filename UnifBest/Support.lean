module

public import UnifBest.SupportFinite
public import UnifBest.SupportInfinite
public import UnifBest.ExponentialSupport

/-!
# The support bound and the high multiplier comparison

The two versions of Proposition 6 are invariant under modifications
of the density on a null set. For Proposition 8 we use the normalized
representative of (30) with an exponential tail starting at `1 - t`.
The case `p = 1` is the unbounded tail, with no finite cutoff.
-/

@[expose] public section

open Real MeasureTheory Set
open scoped NNReal

namespace UnifBest

variable {f V : ℝ → ℝ} {c A v t p b l : ℝ}

/-- Proposition 6, including the a.e. convention for densities on a compact support. -/
theorem support_finite_ae (hl : 0 < l) (hc : 0 < c) (hA : 0 < A)
    (hV : AbsolutelyContinuousOnInterval V 0 c) (hm : MonotoneOn V (Icc 0 c))
    (hf : f =ᵐ[volume] fun z => if |z| ≤ c then A * exp (-V |z|) else 0)
    (hp : IsProbabilityMeasure (law f)) :
    penalizedCapacity l (law f) ≤ uniformJ (l * c ^ 2) +
      (∫ z in Ioc 0 c, max (deriv V z - 2 * l * z) 0) ^ 2 / 8 := by
  rw [law_congr hf] at hp ⊢
  exact support_finite hl hc hA hV hm (fun _ => rfl) hp

/-- Proposition 6, unbounded support. -/
theorem support_infinite_ae {k : ℝ≥0} (hl : 0 < l) (hA : 0 < A)
    (hV : LipschitzOnWith k V (Ici 0)) (hm : MonotoneOn V (Ici 0))
    (hf : f =ᵐ[volume] fun z => A * exp (-V |z|))
    (hp : IsProbabilityMeasure (law f)) (hi : Integrable (fun z : ℝ => z ^ 2) (law f)) :
    penalizedCapacity l (law f) ≤
      (∫ z in Ioi (0 : ℝ), max (deriv V z - 2 * l * z) 0) ^ 2 / 8 := by
  rw [law_congr hf] at hp hi ⊢
  exact support_infinite hl hA hV hm (fun _ => rfl) hp hi

/-- Equations (30)–(31) at peak one half. Symmetry and unimodality
extend the formula to the plateau and the negative half-line. -/
def ExponentialTail (f : ℝ → ℝ) (t p : ℝ) : Prop :=
  (∃ b : ℝ, 0 < b ∧ p = 1 - exp (-b) ∧
    ∀ z : ℝ, 1 - t ≤ z →
      2 * f z = if z ≤ 1 - t + t * b / p then exp (-(p / t) * (z - (1 - t))) else 0) ∨
  (p = 1 ∧ ∀ z : ℝ, 1 - t ≤ z → 2 * f z = exp (-(1 / t) * (z - (1 - t))))

theorem ExponentialTail.params (h : ExponentialTail f t p) : 0 < p ∧ p ≤ 1 := by
  rcases h with ⟨b, hb, rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨arrival_prob_pos hb, sub_le_self _ (exp_pos _).le⟩
  · exact ⟨one_pos, le_rfl⟩

theorem ExponentialTail.plateau (h : ExponentialTail f t p) (ht : 0 < t)
    (hhalf : f 0 = 1 / 2) : f (1 - t) = f 0 := by
  have hp := h.params.1
  rcases h with ⟨b, hb, _, hf⟩ | ⟨_, hf⟩
  · have he := hf (1 - t) le_rfl
    rw [ite_eq_left (le_add_of_nonneg_right (by positivity)), sub_self, mul_zero, exp_zero] at he
    linarith
  · have he := hf (1 - t) le_rfl
    rw [sub_self, mul_zero, exp_zero] at he
    linarith

/-- Proposition 8. The equality case in the multiplier cutoff is included. -/
theorem IsNoise.high_multiplier (h : IsNoise v f) (hv : 0 < v) (hl : 0 < l)
    (ht : 0 < t) (ht' : t ≤ 1) (hhalf : f 0 = 1 / 2) (hform : ExponentialTail f t p)
    (hhigh : p / t ≤ 2 * l * (v ^ 2) ^ ((3 : ℝ)⁻¹)) :
    penalizedCapacity l (law f) < uniformJ (l * v ^ 2) := by
  have hfa := hform.plateau ht hhalf
  rcases hform with ⟨b, hb, hp, hf⟩ | ⟨rfl, hf⟩
  · obtain ⟨V, hV, hm, he, hi⟩ := h.exponential_support_finite hl ht ht' hb hp hhalf hf
    have hp₀ : 0 < p := hp.symm ▸ arrival_prob_pos hb
    have ha := sub_nonneg.mpr ht'
    have hc : 0 < 1 - t + t * b / p := by positivity
    apply h.high_finite hv hl ht ht' hb hp hhalf hf hhigh
    dsimp only
    rw [← hi]
    exact support_finite hl hc (by norm_num : (0 : ℝ) < 1/2) hV hm he h.probability
  · exact h.high_infinite hv hl ht ht' hhalf hfa hhigh
      (h.support_infinite_exponential hl ht ht' hhalf hf)

end UnifBest
