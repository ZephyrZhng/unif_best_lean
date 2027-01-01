# Uniform noise and symmetric log-concave channels

This repository formalizes Yihan Zhang's *Uniform Noise Maximizes Channel Capacity Among Symmetric Log-Concave Distributions*, version 9. The [blueprint](docs/Blueprint.md) maps the proofs to manuscript labels and tracks remaining obligations.

**Theorem 2, Lemmas 3, 5, 7 and 9, and Propositions 6, 8 and 10 are proved. Lemma 4 and Theorem 1 are open.** The [model](UnifBest/Model.lean) and [target statements](UnifBest/Statements.lean) are unchanged from the initial blueprint.

## Moment interpolation

[UnifBest.moment_theorem](UnifBest/Moments.lean) proves `MomentStatement`. For each of the first two absolute moments, equality holds exactly for the uniform and Laplace laws. The proof applies to compact supports as well as unbounded ones. It uses the essential density peak, and its equality cases concern the law, so changes on null sets have no effect.

| Paper | Lean proof |
|---|---|
| Peak, entropy integrability and half-line normalization | [Regularity](UnifBest/Regularity.lean) |
| (11)–(15), including both endpoint criteria | [Flow](UnifBest/Flow.lean), [Slope](UnifBest/Slope.lean), [Endpoints](UnifBest/Endpoints.lean) |
| (16)–(17), including strictness | [Comparison](UnifBest/Comparison.lean), [TailMoments](UnifBest/TailMoments.lean), [TailComparison](UnifBest/TailComparison.lean), [Induction](UnifBest/Induction.lean) |
| (6)–(7), sharpness and direct checks of the two laws | [Moments](UnifBest/Moments.lean), [Examples](UnifBest/Examples.lean), [Extremizers](UnifBest/Extremizers.lean) |
| (18)–(22), superlevel lengths and plateau estimates | [Radius](UnifBest/Radius.lean), [Plateau](UnifBest/Plateau.lean), [Flat](UnifBest/Flat.lean) |
| Counterexamples for every integer order at least three | [Counterexample](UnifBest/Counterexample.lean) |

## Channel capacity

[CapacityStatement](UnifBest/Statements.lean) quantifies over **all** input laws with finite second moment at most the power budget. This includes discrete and singular inputs. The comparison and uniqueness must hold at every fixed pair of positive parameters.

[UnifBest.regularity_theorem](UnifBest/CapacityBounds.lean) proves the original `RegularityStatement`, including finite capacity. [UnifBest.uniform_channel](UnifBest/UniformSolution.lean) proves Lemma 3 for all positive parameters. The construction of a maximizing input and the existence and uniqueness of the multiplier have local proofs.

| Paper | Lean proof |
|---|---|
| (3), Gaussian bounds and entropy minimizer | [GaussianTest](UnifBest/GaussianTest.lean), [CapacityBounds](UnifBest/CapacityBounds.lean) |
| (5), high-power limit and eventual strict inequality for each fixed competitor | [GaussianInput](UnifBest/GaussianInput.lean), [HighSNR](UnifBest/HighSNR.lean) |
| (8)–(10), output divergence, positive residue loss and its attainment | [Split](UnifBest/Split.lean), [Residue](UnifBest/Residue.lean), [GaussianResidue](UnifBest/GaussianResidue.lean), [ResidueEquality](UnifBest/ResidueEquality.lean) |
| (23)–(24), scaling, KL chain rule and test densities | [Golden](UnifBest/Golden.lean), [TestDensity](UnifBest/TestDensity.lean), [Duality](UnifBest/Duality.lean) |
| (25)–(29), periodized Gaussian and the dual certificate | [Theta](UnifBest/Theta.lean), [UniformChannel](UnifBest/UniformChannel.lean) |
| Lemma 3, construction and multiplier | [CdfOutput](UnifBest/CdfOutput.lean), [Attainment](UnifBest/Attainment.lean), [SmallMultiplier](UnifBest/SmallMultiplier.lean), [Multiplier](UnifBest/Multiplier.lean), [UniformSolution](UnifBest/UniformSolution.lean) |

## Width comparison

[Lemma 5](UnifBest/Width.lean) proves the monotonicity of the periodized Gaussian, the two bounds in (35) including the limit at infinity, and the loss estimate (36). The proof includes a local derivation of the [Jacobi triple product](UnifBest/JacobiLimit.lean).

## Truncated exponential tails

[Lemma 7](UnifBest/Drop.lean) proves both bounds in (43) on any probability space for a random variable with rate-one exponential survival. [Truncated](UnifBest/Truncated.lean) computes the moments, and [DropSeries](UnifBest/DropSeries.lean) groups the same exceptional terms as the paper in the exponential series. [ExponentialTail](UnifBest/ExponentialTail.lean) identifies the corresponding superlevel lengths and proves (46).

[Proposition 6](UnifBest/Support.lean) proves (39) for finite and infinite supports without a log-concavity hypothesis. The proof uses a dual test density and Hoeffding's lemma. [Proposition 8](UnifBest/Support.lean) applies (39) and Lemma 5 to the normalized family, including the boundary of the high multiplier range.

[Lemma 9 and Proposition 10](UnifBest/Peak.lean) prove the peak estimate (47) and the low multiplier comparison. Together the two multiplier ranges give `UnifBest.reduced_comparison`, the hypothesis of Lemma 4.

## Remaining work

[Lemma 4](docs/Blueprint.md#localization--open) must extend (33) to every nonuniform symmetric log-concave competitor. [ChannelConvex](UnifBest/ChannelConvex.lean), [NoiseDistance](UnifBest/NoiseDistance.lean) and [ScaleCapacity](UnifBest/ScaleCapacity.lean) prove convexity of the penalized capacity, strict convexity of the perturbation and the scaling identity. The conclusion of Lemma 4 is exactly the input to [`capacity_of_strict_penalized`](UnifBest/UniformSolution.lean).

## Reproduce the checks

With [elan](https://lean-lang.org/install/) installed, run from the repository root

```sh
lake exe cache get UnifBest.lean
./check.sh
```

The compiler and dependencies are pinned. The [check script](check.sh) follows the inventory and replay procedure of [awgn-lean](https://github.com/ZephyrZhng/awgn-lean/blob/main/check.sh). It compares source files with the public imports, builds with warnings as errors, runs [Audit.lean](Audit.lean), and replays each project module through Lean's kernel. The audit checks private declarations as well as public proofs and permits only `propext`, `Classical.choice` and `Quot.sound`. Defining an open proposition does not count as proving it.
