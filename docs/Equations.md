# Equation index

Each row points to the definitions or results used for the indicated display in versions 10 and 11. The [blueprint](Blueprint.md) explains the arguments and conventions. The [result index](../README.md) lists the ten numbered theorems, lemmas and propositions.

Names are relative to `UnifBest`. To inspect a statement, import `UnifBest` and use `#check UnifBest.reflection_identity` for example. Some displays require several lemmas. An entry for a definition gives its mathematical meaning. Its properties are proved separately.

| Equation | Manuscript label | Lean entry points |
|---|---|---|
| (1) | `eqn:channel` | [`information`](../UnifBest/Model.lean) |
| (2) | `eqn:cap` | [`capacity`](../UnifBest/Model.lean), [`Admissible`](../UnifBest/Model.lean) |
| (3) | `eqn:gaussian` | [`IsNoise.gaussian_bounds`](../UnifBest/CapacityBounds.lean) |
| (4) | `eqn:main` | [`capacity_theorem`](../UnifBest/Localization.lean) |
| (5) | `eqn:highsnr` | [`CenteredDensity.high_snr`](../UnifBest/GeneralHighSNR.lean) |
| (6) | `eqn:interpolation` | [`moment_theorem`](../UnifBest/Moments.lean) |
| (7) | `eqn:sharp` | [`entropy_sharp`](../UnifBest/Moments.lean) |
| (8) | `eqn:split` | [`IsNoise.information_split`](../UnifBest/Split.lean) |
| (9) | `eqn:residueloss` | [`outputLaw_residue`](../UnifBest/Residue.lean), [`residue_loss`](../UnifBest/Residue.lean), [`gaussian_residue_loss_pos`](../UnifBest/GaussianResidue.lean) |
| (10) | `eqn:target` | [`IsNoise.residue_comparison`](../UnifBest/Localization.lean) |
| (11) | `eqn:excess` | [`tail`](../UnifBest/Tail.lean), [`tailScale`](../UnifBest/Tail.lean), [`tailEntropy`](../UnifBest/Tail.lean) |
| (12) | `eqn:flow` | [`IsNoise.tailScale_rightDeriv`](../UnifBest/Flow.lean), [`IsNoise.tailEntropy_rightDeriv`](../UnifBest/Flow.lean) |
| (13) | `eqn:initial` | [`IsNoise.tail_initial`](../UnifBest/Induction.lean) |
| (14) | `eqn:cdf` | [`IsNoise.tail_cdf`](../UnifBest/Flow.lean) |
| (15) | `eqn:slope` | [`tailEntropy_of_cdf`](../UnifBest/Slope.lean), [`slopeIntegral_lower`](../UnifBest/Slope.lean) |
| (16) | `eqn:induction` | [`IsNoise.tail_moment_and_contact`](../UnifBest/Induction.lean) |
| (17) | `eqn:endpoints` | [`tailComparison_one`](../UnifBest/Comparison.lean), [`tailComparison_two`](../UnifBest/Comparison.lean) |
| (18) | `eqn:radius` | [`IsNoise.lintegral_radius`](../UnifBest/Radius.lean) |
| (19) | `eqn:three` | [`IsNoise.radius_integral`](../UnifBest/Radius.lean), [`IsNoise.radius_sq`](../UnifBest/Radius.lean), [`IsNoise.radius_cube`](../UnifBest/Radius.lean) |
| (20) | `eqn:tailentropy` | [`IsNoise.plateau_entropy`](../UnifBest/Plateau.lean), [`IsNoise.radius_eq_excessLength`](../UnifBest/Flat.lean) |
| (21) | `eqn:tailmoments` | [`IsNoise.excessLength_pow`](../UnifBest/Flat.lean), [`IsNoise.excessLength_moments`](../UnifBest/Flat.lean) |
| (22) | `eqn:flat` | [`IsNoise.flat`](../UnifBest/Flat.lean) |
| (23) | `eqn:J` | [`penalizedCapacity`](../UnifBest/Duality.lean) |
| (24) | `eqn:dual` | [`golden_formula_integral`](../UnifBest/GeneralDual.lean), [`extended_penalizedCapacity_dual`](../UnifBest/GeneralDual.lean) |
| (25) | `eqn:theta` | [`theta`](../UnifBest/Theta.lean), [`uniformTest`](../UnifBest/Theta.lean) |
| (26) | `eqn:Q` | [`uniformQ`](../UnifBest/Theta.lean), [`uniformTest_secondMoment`](../UnifBest/Theta.lean) |
| (27) | `eqn:L` | [`uniformLoss_eq_log_sum`](../UnifBest/Theta.lean), [`uniformLoss_convex`](../UnifBest/Theta.lean) |
| (28) | `eqn:Juniform` | [`uniform_J`](../UnifBest/UniformSolution.lean), [`uniform_penalized`](../UnifBest/UniformSolution.lean) |
| (29) | `eqn:uniformdual` | [`uniform_symbolCost`](../UnifBest/UniformChannel.lean) |
| (30) | `eqn:density` | [`ExponentialTail`](../UnifBest/Support.lean) |
| (31) | `eqn:params` | [`ExponentialTail.params`](../UnifBest/Support.lean), [`reduced_family`](../UnifBest/ReducedFamily.lean) |
| (32) | `eqn:TR` | [`excessLength_truncated`](../UnifBest/ExponentialTail.lean), [`excessLength_exponential`](../UnifBest/ExponentialTail.lean) |
| (33) | `eqn:goal` | [`reduced_comparison`](../UnifBest/Peak.lean), [`strict_penalized_comparison`](../UnifBest/Localization.lean) |
| (34) | `eqn:perturb` | [`perturbed`](../UnifBest/Localization.lean), [`perturbed_strict`](../UnifBest/Localization.lean) |
| (35) | `eqn:widthchange` | [`width_change`](../UnifBest/Width.lean), [`width_change_infinite`](../UnifBest/Width.lean) |
| (36) | `eqn:loss` | [`uniformJ_loss_le_sinh`](../UnifBest/FourierProduct.lean) |
| (37) | `eqn:Jacobi` | [`uniformJ_eq_gaussianTerm_sub_lambert`](../UnifBest/FourierProduct.lean), [`uniformJ_spatial`](../UnifBest/SpatialProduct.lean) |
| (38) | `eqn:sinh` | [`neg_lambert_deriv_sinh`](../UnifBest/LambertDerivative.lean), [`lambert_scaled_rate_hasSum`](../UnifBest/LambertDerivative.lean) |
| (39) | `eqn:support` | [`support_finite_ae`](../UnifBest/Support.lean), [`support_infinite_ae`](../UnifBest/Support.lean) |
| (40) | `eqn:reflection` | [`reflection_identity`](../UnifBest/ShiftOrder.lean), [`shift_order`](../UnifBest/ShiftOrder.lean), [`shift_order_real`](../UnifBest/ShiftOrder.lean) |
| (41) | `eqn:lift` | [`residueTilt`](../UnifBest/ResidueTilt.lean), [`residueTilt_integral`](../UnifBest/ResidueTilt.lean) |
| (42) | `eqn:corrections` | [`exists_support_potentials`](../UnifBest/SupportPotential.lean), [`exists_support_potential_unbounded`](../UnifBest/SupportPotential.lean) |
| (43) | `eqn:drop` | [`truncated_drop_of_survival`](../UnifBest/Drop.lean) |
| (44) | `eqn:gain` | [`support_gain`](../UnifBest/Gain.lean), [`support_gain_infinite`](../UnifBest/Gain.lean) |
| (45) | `eqn:triangle` | [`triangle_integral`](../UnifBest/TriangleIntegral.lean), [`triangle_integral_le`](../UnifBest/TriangleIntegral.lean) |
| (46) | `eqn:rate` | [`IsNoise.exponential_rate`](../UnifBest/ExponentialTail.lean), [`IsNoise.exponential_parameters`](../UnifBest/TailParameters.lean) |
| (47) | `eqn:peak` | [`IsNoise.peak`](../UnifBest/Peak.lean) |
| (48) | `eqn:pair` | [`curvature_pair`](../UnifBest/Curvature.lean) |
| (49) | `eqn:remainder` | [`IsNoise.window_remainder`](../UnifBest/IntegratedRemainder.lean) |
| (50) | `eqn:gaussaux` | [`low_large_entropy`](../UnifBest/LowLarge.lean), [`IsNoise.low_large_tail`](../UnifBest/Low.lean) |
