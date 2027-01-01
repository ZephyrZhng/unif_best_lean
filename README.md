# Uniform noise and symmetric log-concave channels

This repository formalizes Yihan Zhang's *Uniform Noise Maximizes Channel Capacity Among Symmetric Log-Concave Distributions*, version 9. The [blueprint](docs/Blueprint.md) maps the proofs to manuscript labels and tracks remaining obligations.

**Theorem 2 is proved. Theorem 1 is open.** The [model](UnifBest/Model.lean) and [target statements](UnifBest/Statements.lean) are unchanged from the initial blueprint.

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

## Reproduce the checks

With [elan](https://lean-lang.org/install/) installed, run from the repository root

```sh
lake exe cache get UnifBest.lean
./check.sh
```

The compiler and dependencies are pinned. The [check script](check.sh) follows the inventory and replay procedure of [awgn-lean](https://github.com/ZephyrZhng/awgn-lean/blob/main/check.sh). It compares source files with the public imports, builds with warnings as errors, runs [Audit.lean](Audit.lean), and replays each project module through Lean's kernel. The audit checks private declarations as well as public proofs and permits only `propext`, `Classical.choice` and `Quot.sound`. Defining an open proposition does not count as proving it.
