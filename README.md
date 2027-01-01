# Uniform noise and symmetric log-concave channels

This repository formalizes Yihan Zhang's *Uniform Noise Maximizes Channel Capacity Among Symmetric Log-Concave Distributions*, version 10. The [blueprint](docs/Blueprint.md) explains the proofs. The [equation index](docs/Equations.md) links each of the 50 numbered displays to Lean definitions and results.

**All ten numbered results are proved in Lean**, including the equality cases of both main theorems. The [model](UnifBest/Model.lean) and [target statements](UnifBest/Statements.lean) are unchanged from the initial blueprint.

| Manuscript | Checked declaration |
|---|---|
| Theorem 1 | [`capacity_theorem : CapacityStatement`](UnifBest/Localization.lean) |
| Theorem 2 | [`moment_theorem : MomentStatement`](UnifBest/Moments.lean) |
| Lemma 3 | [`uniform_channel`](UnifBest/UniformSolution.lean) |
| Lemma 4 | [`localization`](UnifBest/Localization.lean) |
| Lemma 5 | [`width_lemma`](UnifBest/Width.lean) |
| Proposition 6 | [`support_finite_ae`, `support_infinite_ae`](UnifBest/Support.lean) |
| Lemma 7 | [`truncated_drop_of_survival`](UnifBest/Drop.lean) |
| Proposition 8 | [`IsNoise.high_multiplier`](UnifBest/Support.lean) |
| Lemma 9 | [`IsNoise.peak`](UnifBest/Peak.lean) |
| Proposition 10 | [`IsNoise.low_multiplier`](UnifBest/Peak.lean) |

Import `UnifBest` and open the `UnifBest` namespace to use these results. [Audit.lean](Audit.lean) checks both main theorems against the original statements and again with the quantifiers and equality cases written out.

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

[CapacityStatement](UnifBest/Statements.lean) quantifies over **all** input laws with finite second moment at most the power budget. This includes discrete and singular inputs. Theorem 1 proves the comparison and uniqueness at every fixed pair of positive parameters.

[UnifBest.regularity_theorem](UnifBest/CapacityBounds.lean) proves the original `RegularityStatement`, including finite capacity. [UnifBest.uniform_channel](UnifBest/UniformSolution.lean) proves Lemma 3 for all positive parameters. The construction of a maximizing input and the existence and uniqueness of the multiplier have local proofs.

| Paper | Lean proof |
|---|---|
| (3), Gaussian bounds and entropy minimizer | [GaussianTest](UnifBest/GaussianTest.lean), [CapacityBounds](UnifBest/CapacityBounds.lean) |
| (5), high-power limit and eventual strict inequality for each fixed competitor | [GaussianInput](UnifBest/GaussianInput.lean), [GeneralHighSNR](UnifBest/GeneralHighSNR.lean), [HighSNR](UnifBest/HighSNR.lean) |
| (8)–(10), output divergence, positive residue loss and its attainment | [Split](UnifBest/Split.lean), [Residue](UnifBest/Residue.lean), [GaussianResidue](UnifBest/GaussianResidue.lean), [ResidueEquality](UnifBest/ResidueEquality.lean) |
| (23)–(24), scaling, KL chain rule and test densities | [Golden](UnifBest/Golden.lean), [TestDensity](UnifBest/TestDensity.lean), [Duality](UnifBest/Duality.lean), [GeneralDual](UnifBest/GeneralDual.lean) |
| (25)–(29), periodized Gaussian and the dual certificate | [Theta](UnifBest/Theta.lean), [UniformChannel](UnifBest/UniformChannel.lean) |
| Lemma 3, construction and multiplier | [CdfOutput](UnifBest/CdfOutput.lean), [Attainment](UnifBest/Attainment.lean), [SmallMultiplier](UnifBest/SmallMultiplier.lean), [Multiplier](UnifBest/Multiplier.lean), [UniformSolution](UnifBest/UniformSolution.lean) |

[TwoIntervals](UnifBest/TwoIntervals.lean) proves the example in the introduction. Without log-concavity, even symmetric densities at a fixed positive variance give arbitrarily large capacity at every positive power.

[AsymmetricExample](UnifBest/AsymmetricExample.lean) proves that the comparison can reverse when symmetry is dropped. The centered exponential of variance $\sigma^2$ strictly beats uniform noise of that variance whenever $u\ge 2\sigma^2$. This is a sufficient threshold.

## Width comparison

[Lemma 5](UnifBest/Width.lean) proves the monotonicity of the periodized Gaussian, the two bounds in (35) including the limit at infinity, and the loss estimate (36). The proof includes a local derivation of the [Jacobi triple product](UnifBest/JacobiLimit.lean).

## Truncated exponential tails

[ReducedFamily](UnifBest/ReducedFamily.lean) constructs the normalized density for every parameter pair in $(0,1]^2$ and proves uniqueness under the stated endpoint convention.

[Lemma 7](UnifBest/Drop.lean) proves both bounds in (43) on any probability space for a random variable with rate-one exponential survival. [Truncated](UnifBest/Truncated.lean) computes the moments, and [DropSeries](UnifBest/DropSeries.lean) groups the same exceptional terms as the paper in the exponential series. [ExponentialTail](UnifBest/ExponentialTail.lean) identifies the corresponding superlevel lengths and proves (46).

[Proposition 6](UnifBest/Support.lean) proves (39) for finite and infinite supports without a log-concavity hypothesis. The [reflection identity](UnifBest/ShiftOrder.lean) (40) reduces the dual bound to the zero input symbol. Equations (41)–(42) construct the [test density](UnifBest/ResidueTilt.lean) and [slope corrections](UnifBest/SupportPotential.lean). [Proposition 8](UnifBest/Support.lean) applies (39) and Lemma 5 to the normalized family, including the boundary of the high multiplier range.

[Lemma 9 and Proposition 10](UnifBest/Peak.lean) prove the peak estimate (47) and the low multiplier comparison. Together the two multiplier ranges give `UnifBest.reduced_comparison`, the hypothesis of Lemma 4.

## Localization and the capacity theorem

[Lemma 4](UnifBest/Localization.lean) extends the strict comparison to all nonuniform competitors. [Decomposition](UnifBest/Decomposition.lean) rules out any bounded-support maximizer whose log-density bends after the plateau. [CompactAll](UnifBest/CompactAll.lean) and [PenalizedContinuity](UnifBest/PenalizedContinuity.lean) allow passage to unbounded supports and then to zero perturbation. The proof keeps the distance to uniform through both limits to preserve uniqueness.

[Translation](UnifBest/Translation.lean) identifies all maximizers when the symmetry center is arbitrary. [GaussianGain](UnifBest/GaussianGain.lean) proves the Gaussian capacity formula, the maximum gain, the strict finite-power bound and its high-power limit.

## Reproduce the checks

With [elan](https://lean-lang.org/install/) installed, run from the repository root

```sh
lake exe cache get UnifBest.lean
./check.sh
```

The compiler and dependencies are pinned. The [check script](check.sh) follows the inventory and replay procedure of [awgn-lean](https://github.com/ZephyrZhng/awgn-lean/blob/main/check.sh). It compares source files with the public imports, builds with warnings as errors, runs [Audit.lean](Audit.lean), and replays each project module through Lean's kernel. The audit checks private declarations as well as public proofs and permits only `propext`, `Classical.choice` and `Quot.sound`.

When the manuscript is available locally, run `python3 check-paper.py ../unif_best.tex` after compiling the paper and building Lean. This checks the source revision, the numbers and labels in the LaTeX auxiliary file, and the Lean names in the equation index. Correspondence of the mathematical arguments requires review of the proofs.
