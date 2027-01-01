module

public import UnifBest.Directions
public import UnifBest.ChooseDirection
public import UnifBest.PerturbNoise

/-!
# Decomposition on a bounded interval

A bend after the plateau supplies three independent directions.
Imposing the two moments leaves a perturbation of each sign. Both
components have the original variance and obey the original cutoff.
-/

public section
open MeasureTheory Set Real

namespace UnifBest.IsNoise

variable {v D : ℝ} {f : ℝ → ℝ}

/-- The bounded-support extremality step in Lemma 4. -/
theorem decompose (h : IsNoise v f) (hD : ∀ x, D < |x| → f x = 0) (hs : ¬ StraightTail f) :
    ∃ g k : ℝ → ℝ, IsNoise v g ∧ IsNoise v k ∧
      (∀ x, D < |x| → g x = 0) ∧ (∀ x, D < |x| → k x = 0) ∧
      law g ≠ law k ∧ ∀ x, f x = 1/2 * g x + (1 - 1/2) * k x := by
  obtain ⟨b, d, hb, hd, hbi, hdi, hind⟩ := h.independent_cuts hs
  have hP := h.cutPotential_continuous hb hbi
  have hQ := h.cutPotential_continuous hd hdi
  obtain ⟨a, r, s, hrs, hr, hq, hu, hm, hp⟩ := h.choose_direction hD hP hQ
  let u (x : ℝ) := a + r * cutPotential f b x + s * cutPotential f d x
  have hc : Continuous u := by unfold u; fun_prop
  have he (x : ℝ) : u x = u (-x) := by simp [u, cutPotential]
  have hplus := h.perturb hc he hu (h.cut_combination_convex hb hd hbi hdi a hr hq) hm hp
  have hminus : IsNoise v (fun x => f x * (1 + -u x)) := by
    refine h.perturb (u := fun x => -u x) hc.neg (fun x => congrArg Neg.neg (he x))
      (fun x hx => by rw [abs_neg]; exact hu x hx) ?_ ?_ ?_
    · have hneg := h.cut_combination_convex hb hd hbi hdi (-a) (r := -r) (q := -s)
        (by rwa [abs_neg]) (by rwa [abs_neg])
      simpa only [u, potential, neg_mul, neg_add, neg_add_rev, add_comm] using hneg
    · simp only [u, mul_neg, integral_neg, hm, neg_zero]
    · simp only [u, neg_mul, mul_neg, integral_neg, hp, neg_zero]
  refine ⟨_, _, hplus, hminus, fun x hx => by simp [hD x hx],
    fun x hx => by simp [hD x hx], h.perturb_ne hc (hind a r s hrs) hplus hminus,
    fun x => ?_⟩
  ring

end UnifBest.IsNoise
