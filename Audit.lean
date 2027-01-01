-- Intentionally omit the `module` command. A non-module audit loads the
-- private part of every imported module, including unused private proofs.
import Lean
import UnifBest

/-!
Check the transitive axioms of declarations in every project module imported
by UnifBest. Checking module membership also covers private definitions and
lemmas declared outside the main namespace. Auditing a proposition checks its
definition only. A proof is a separate declaration.
-/

open Lean

#check (UnifBest.capacity_theorem : UnifBest.CapacityStatement)
#print axioms UnifBest.capacity_theorem
#check (UnifBest.localization : UnifBest.ReducedComparison → UnifBest.StrictPenalizedComparison)
#print axioms UnifBest.localization
#print axioms UnifBest.strict_penalized_comparison
#check (UnifBest.moment_theorem : UnifBest.MomentStatement)
#print axioms UnifBest.moment_theorem
#print axioms UnifBest.entropy_sharp
#print axioms UnifBest.IsNoise.plateau_flat
#print axioms UnifBest.Plateau.counterexample
#check (UnifBest.regularity_theorem : UnifBest.RegularityStatement)
#print axioms UnifBest.regularity_theorem
#print axioms UnifBest.IsNoise.high_snr
#print axioms UnifBest.uniform_channel
#print axioms UnifBest.uniform_capacity_attained
#print axioms UnifBest.uniform_outputLoss_eq_residue
#check (UnifBest.capacity_of_strict_penalized :
  UnifBest.StrictPenalizedComparison → UnifBest.CapacityStatement)
#print axioms UnifBest.capacity_of_strict_penalized
#print axioms UnifBest.Jacobi.triple_product_limit
#print axioms UnifBest.width_lemma
#print axioms UnifBest.truncated_drop_of_survival
#print axioms UnifBest.IsNoise.high_finite
#print axioms UnifBest.IsNoise.high_infinite
#print axioms UnifBest.reflection_identity
#print axioms UnifBest.support_finite_ae
#print axioms UnifBest.support_infinite_ae
#print axioms UnifBest.IsNoise.high_multiplier
#print axioms UnifBest.IsNoise.low_large_tail
#print axioms UnifBest.IsNoise.low_of_peak
#print axioms UnifBest.IsNoise.peak
#print axioms UnifBest.IsNoise.low_multiplier
#print axioms UnifBest.reduced_comparison
#print axioms UnifBest.IsNoise.window_remainder
#print axioms UnifBest.IsNoise.one_sided_bounds
#print axioms UnifBest.penalizedCapacity_convex
#print axioms UnifBest.IsNoise.noiseDistance_strict
#print axioms UnifBest.IsNoise.penalizedCapacity_scale
#print axioms UnifBest.IsNoise.tendsto_penalizedCapacity
#print axioms UnifBest.compact_noise_all
#print axioms UnifBest.IsNoise.approximate_bounded
#print axioms UnifBest.IsNoise.decompose
#print axioms UnifBest.IsNoise.straight_scaled_representation
#print axioms UnifBest.IsNoise.residue_comparison
#print axioms UnifBest.laplace_capacity_lt
#print axioms UnifBest.translated_maximizers
#print axioms UnifBest.gaussian_capacity
#print axioms UnifBest.gaussian_gain_isGreatest
#print axioms UnifBest.uniform_gaussian_gain_lt
#print axioms UnifBest.uniform_gaussian_gain_tendsto

#print axioms UnifBest.golden_formula_integral
#print axioms UnifBest.extended_penalizedCapacity_dual
#print axioms UnifBest.reduced_family
#print axioms UnifBest.CenteredDensity.high_snr
#print axioms UnifBest.twoIntervals.fixed_variance
#print axioms UnifBest.twoIntervals.not_logConcave
#print axioms UnifBest.twoIntervals.gaussian_information_lower
#print axioms UnifBest.two_intervals_unbounded
#print axioms UnifBest.asymmetric_counterexample
#print axioms UnifBest.centeredExponential.uniform_lt_of_two_mul_sq_le

-- Check both main results against explicit statements as well.
example (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (f : ℝ → ℝ) (hf : UnifBest.IsNoise v f) :
    UnifBest.capacity u (UnifBest.law f) ≤ UnifBest.capacity u (UnifBest.uniformLaw v) ∧
    (UnifBest.capacity u (UnifBest.law f) = UnifBest.capacity u (UnifBest.uniformLaw v) ↔
      UnifBest.law f = UnifBest.uniformLaw v) :=
  UnifBest.capacity_theorem u v hu hv f hf

example (v : ℝ) (hv : 0 < v) (f : ℝ → ℝ) (hf : UnifBest.IsNoise v f)
    (k : ℕ) (hk : k = 1 ∨ k = 2) :
    UnifBest.absMoment f k ≤ UnifBest.interpolatedMoment f k ∧
    (UnifBest.absMoment f k = UnifBest.interpolatedMoment f k ↔
      UnifBest.law f = UnifBest.uniformLaw (UnifBest.scale f) ∨
      UnifBest.law f = UnifBest.laplaceLaw (UnifBest.scale f)) :=
  UnifBest.moment_theorem v hv f hf k hk

run_elab do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let header := (← getEnv).header
  if header.isModule then
    throwError "Audit.lean must load private declarations. Remove the module command."
  let mut checked : Nat := 0
  let mut privateCount : Nat := 0
  let mut moduleCount : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if (`UnifBest).isPrefixOf mod then
      moduleCount := moduleCount + 1
      for decl in data.constNames do
        if isPrivateName decl then
          privateCount := privateCount + 1
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} depends on {ax}"
        checked := checked + 1
  if checked == 0 then
    throwError "No project declarations found"
  if privateCount == 0 then
    throwError "No private declarations found. Check the audit import mode."
  logInfo m!"Checked {checked} declarations ({privateCount} private) in {moduleCount} modules."
