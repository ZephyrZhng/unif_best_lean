module

public import UnifBest.FourierProduct
public import UnifBest.SpatialProduct
public import UnifBest.LambertBounds
public import UnifBest.WidthCalculus

/-!
# Lemma 5. Changing the width of the uniform channel

The Fourier and spatial product identities control opposite ends of
the multiplier range. The lower bound remains strict at infinity.
-/

public section
open Real Set Filter
open scoped Topology

namespace UnifBest

variable {ρ z l v c : ℝ}

theorem uniformJ_deriv_bounds (r : ℝ) (hr : 0 < r) :
    DifferentiableAt ℝ uniformJ r ∧ 1 / 5 * min r 1 < -(r ^ 2) * deriv uniformJ r ∧
      -(r ^ 2) * deriv uniformJ r ≤ min (r / 2) (π ^ 2 / 48) :=
  jacobi_deriv_bounds (fun _ => uniformJ_eq_gaussianTerm_sub_lambert)
    (fun _ => uniformJ_spatial) hr

theorem uniformJ_tendsto : Tendsto uniformJ atTop (𝓝 0) :=
  uniformJ_tendsto_of_spatial (fun _ => uniformJ_spatial)

theorem width_change (hρ : 0 < ρ) (hz : ρ < z) :
    (1 - ρ / z) / (5 * max 1 ρ) < uniformJ ρ - uniformJ z ∧
    uniformJ ρ - uniformJ z ≤ min (1 / 2 * log (z / ρ)) (π ^ 2 / 48 * (1 / ρ - 1 / z)) :=
  width_change_of_deriv uniformJ_deriv_bounds hρ hz

theorem width_change_infinite (hρ : 0 < ρ) :
    1 / (5 * max 1 ρ) < uniformJ ρ ∧ uniformJ ρ ≤ π ^ 2 / (48 * ρ) :=
  width_change_infinite_of_deriv uniformJ_deriv_bounds uniformJ_tendsto hρ

theorem width_change_scaled (hl : 0 < l) (hv : 0 < v) (hc : v < c) :
    (1 - v ^ 2 / c ^ 2) / (5 * max 1 (l * v ^ 2)) <
      uniformJ (l * v ^ 2) - uniformJ (l * c ^ 2) :=
  width_change_scaled_of_deriv uniformJ_deriv_bounds hl hv hc

/-- All assertions of Lemma 5, with the endpoint in (35) written separately. -/
theorem width_lemma (hl : 0 < l) (hv : 0 < v) (hρ : 0 < ρ) :
    AntitoneOn (theta l v) (Icc 0 v) ∧
    (∀ z, ρ < z → (1 - ρ / z) / (5 * max 1 ρ) < uniformJ ρ - uniformJ z ∧
      uniformJ ρ - uniformJ z ≤ min (1 / 2 * log (z / ρ)) (π ^ 2 / 48 * (1 / ρ - 1 / z))) ∧
    (1 / (5 * max 1 ρ) < uniformJ ρ ∧ uniformJ ρ ≤ π ^ 2 / (48 * ρ)) ∧
    (0 < gaussianTerm ρ - uniformJ ρ ∧
      gaussianTerm ρ - uniformJ ρ ≤ 1 / (4 * sinh (π ^ 2 / (4 * ρ)) ^ 2)) :=
  ⟨theta_antitoneOn hl hv, fun _ => width_change hρ, width_change_infinite hρ,
    uniformJ_loss_le_sinh hρ⟩

end UnifBest
