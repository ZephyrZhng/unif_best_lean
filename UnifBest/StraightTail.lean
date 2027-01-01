module

public import UnifBest.Regularity

/-!
# Affine log-density after the plateau

Only values in the interior of the support enter the test. The last
point `w` ensures that a jump at a finite endpoint has no effect.
-/

public section

open MeasureTheory Real Filter
open scoped Topology

namespace UnifBest

/-- The right-hand log-density is affine wherever it lies strictly
below its maximum in the interior of the support. -/
@[expose] def StraightTail (f : ℝ → ℝ) : Prop :=
  ∀ x y z w : ℝ, 0 ≤ x → x < y → y < z → z < w → f x < f 0 → 0 < f w →
    (log (f y) - log (f x)) * (z - x) = (log (f z) - log (f x)) * (y - x)

end UnifBest
