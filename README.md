# unif_best_lean
Lean formalization of the optimality of uniform noise among symmetric log-concave distributions

The reference is Yihan Zhang's *Uniform Noise Maximizes Channel Capacity Among Symmetric Log-Concave Distributions*, version 9. The [proof blueprint](docs/Blueprint.md) gives the dependencies and the manuscript labels for all ten numbered results.

## What Lean has checked

The [channel model](UnifBest/Model.lean) and [statements](UnifBest/Statements.lean) compile. **Both main theorems are open.** A definition of a proposition specifies what remains to be proved. The [first seven lemmas](UnifBest/Basic.lean) establish elementary facts about the model, including admissibility of the zero input, invariance under changes on null sets and monotonicity of capacity in the power budget.

## Where to start reading

1. [Theorem 1](UnifBest/Statements.lean#L21) compares capacities at each fixed pair of positive parameters $u,v$. The input can have any Borel probability law with second moment at most $u$. The definition of mutual information takes the product of the input and noise laws before forming the joint law of the input and output. The equality criterion concerns the noise law.
2. [Theorem 2](UnifBest/Statements.lean#L28) gives an inequality and an equality criterion for **each** of $k=1,2$. Both extremizers are parametrized by the same density peak. The first proof milestone is the argument by conditioning on a tail, including strictness.
3. [Regularity](UnifBest/Statements.lean#L37) collects further conclusions needed to use real-valued entropies, moments and capacities. These obligations introduce no extra assumptions in either theorem.

Two simple tests illustrate what the equality criteria must say. The uniform noise on $[-v,v)$ should attain equality in both theorems. A centered Laplace noise of scale $v/\sqrt{6}$ has the same second moment. It should attain equality in both moment bounds and have strictly smaller capacity at every positive power. Proving these statements about the examples is part of the remaining work.

## Build and audit

Install [Lean via elan](https://lean-lang.org/install/). From the repository root run

```sh
lake exe cache get UnifBest.lean
lake build
lake env lean Audit.lean
```

The toolchain and dependency revisions are pinned in `lean-toolchain` and `lake-manifest.json`. No dependency update is required. Keep every project module reachable from `UnifBest.lean`. The [audit](Audit.lean) inspects transitive axiom dependencies of declarations in the imported project modules and permits only `propext`, `Classical.choice` and `Quot.sound`.

## Completion criterion

For each result, compare the formal statement with the manuscript, record where each step of the argument is proved and check its equality cases. Every external mathematical input must have a checked proof in the repository or in a pinned dependency. Any intermediate result conditional on an outstanding step remains explicitly conditional. A successful build and axiom audit alone cannot detect a strengthened hypothesis or an unproved target stated as a definition.
