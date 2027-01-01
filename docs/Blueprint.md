# Proof blueprint

**Uniform Noise Maximizes Channel Capacity Among Symmetric Log-Concave Distributions**, Yihan Zhang. The reference is version 9 of `unif_best.tex`, SHA-256 `779f8756ee87122bc9390c4317e2c209996cf2e0294eb12ede7dd83cf3d784a0`.

Theorem 2 is complete. Theorem 1 and the eight numbered lemmas and propositions in its proof remain open. Numbers and labels refer to the manuscript. An arrow indicates a step used downstream. In particular, Lemma 4 is an implication. Propositions 8 and 10 supply its premise.

```mermaid
flowchart TD
    T2["Theorem 2 · Moments"] --> R["Superlevel sets (18)–(22)"]
    D["Duality (23)–(24)"] --> L3["Lemma 3 · Uniform channel"]
    R --> F["Reduced family (30)–(32)"]
    T2 --> L4["Lemma 4 · Localization"]
    L3 --> L4
    F --> L4
    L3 --> P6["Proposition 6 · Support"]
    L5["Lemma 5 · Width"] --> P6
    P6 --> P8["Proposition 8"]
    L7["Lemma 7 · Truncation"] --> P8
    L5 --> P8
    F --> P8
    F --> L9["Lemma 9 · Peak"]
    L3 --> L9
    L9 --> P10["Proposition 10"]
    L5 --> P10
    P8 --> G["Strict comparison (33)"]
    P10 --> G
    L4 --> A["All nonuniform laws"]
    G --> A
    A --> T1["Theorem 1 · Capacity"]
    L3 --> T1
```

## What the statements must preserve

- In (1)–(2), take the product of **arbitrary** real input and noise laws and push it forward under $(x,z)\mapsto(x,x+z)$. Mutual information is the relative entropy of this joint law with respect to the product of its marginals. Include atomic and singular inputs. Require finite second moment and $\mathbb E X^2\le u$. An inequality involving only the real integral can admit a nonintegrable input, since that integral defaults to zero in this case.
- Use a measurable, even, log-concave representative of the noise density. Allow zeros, including outside bounded support. Use the essential supremum for the peak and equality of laws or almost everywhere equality of densities for all extremizers. Endpoints of the uniform interval carry no mass.
- Establish integrability of entropy and finiteness of information before using real-valued identities. Justify each supremum by nonemptiness and an upper bound, or work in extended values until finiteness is proved. Use natural logarithms throughout.

## Theorem 2 (`thm:entropy`) — proved

[UnifBest.moment_theorem](../UnifBest/Moments.lean) has the exact type `MomentStatement`. The definition remains unchanged. [The audit](../Audit.lean) checks the proof separately from the statement.

1. [Regularity](../UnifBest/Regularity.lean) identifies the essential peak with the value at zero, establishes continuity on the interior of the positivity set, and proves the integrability claims. For the lower bound on the entropy integrand it uses the second moment and the integrable Gaussian envelope $e^{-z^2}$.
2. [Tail](../UnifBest/Tail.lean) works in the original spatial coordinates on the positive half-line. The conditional scale is the tail integral divided by the density at the threshold. Its value at zero is $m$. The factors of two cancel from both the scale and the conditional entropy. [Flow](../UnifBest/Flow.lean) proves the two right-derivative identities (12) at every nonnegative threshold with positive tail mass, and (14) by submultiplicativity and an integrated exponential tangent.
3. [Slope](../UnifBest/Slope.lean) uses the probability integral transform to derive (15), including both endpoints, and (13). [Endpoints](../UnifBest/Endpoints.lean) recovers the uniform law by mass comparison and the Laplace law by an integrating factor. [Examples](../UnifBest/Examples.lean) computes all moments of both laws and proves the converse for any representative.
4. [Induction](../UnifBest/Induction.lean) proves (16) at each threshold with positive tail mass. The [comparison principle](../UnifBest/TailComparison.lean) stops at an interior point where the left side has dropped below a hypothetical positive violation. This handles finite and infinite supports together. At equality the right derivatives agree. The strict [scalar estimate](../UnifBest/Comparison.lean) (17) forces entropy zero or one. [Moments](../UnifBest/Moments.lean) gives (6) and (7), and [Extremizers](../UnifBest/Extremizers.lean) proves optimality of the coefficient at each fixed variance.

### Superlevel sets and the range of moment orders — proved

[Radius](../UnifBest/Radius.lean) proves the layer-cake identity (18) and moments (19). [Plateau](../UnifBest/Plateau.lean) identifies the maximal plateau, conditional excess density and entropy. [Flat](../UnifBest/Flat.lean) identifies its superlevel lengths, applies the threshold estimates to get (21), and proves both inequalities in (22). [Counterexample](../UnifBest/Counterexample.lean) verifies the plateau-exponential density and strict failure for every integer order at least three near $t=1$ from the left. It suffices to differentiate the lower bound from the first two terms of the translated moment. This has the same value and derivative at one as the full moment.

## The uniform channel and localization

**Lemma 3 (`lem:uniform`).** Prove scaling for the penalized supremum (23) by a change of variables. Derive the dual bound (24) from the golden formula for mutual information. Establish local uniform convergence of the differentiated Gaussian sums, the second moment formula and convexity of $L_v$ in (25)–(27). Periodicity gives (29) for every input symbol. Two obligations from Zhang's earlier uniform noise paper are essential here.

- Lemma 3 there gives strict decrease, continuity and the endpoint limits of $Q_v(\lambda)-v^2/3$.
- Theorem 1 there gives an input of precisely this power whose output density is $g_{\lambda,v}$. Use attainability to prove equality in (28) and the capacity formula for every $u>0$.

Also prove (8)–(9) by expanding relative entropy and reducing modulo $2v$. Identify the conditional laws on each residue class to certify equality in (9) for the attaining input.

**Lemma 4 (`lem:mixture`).** Parametrize (30) by $(t,p)\in(0,1]^2$ as in (31)–(32), with $p=1$ denoting infinite support. Prove the implication from (33) on this family to (33) for every nonuniform competitor.

1. Prove strict convexity of (34) along admissible mixtures using convexity of mutual information in the channel. Use Theorem 2 to bound density peaks and obtain the minimum entropy bound in (3) via (7). Combine this with Gaussian maximum entropy to restrict the power uniformly. Apply the entropy continuity result of Ghourchian, Gohari and Amini, Theorem 1, together with $L^1$ contraction under convolution.
2. On bounded support, formalize the compactness and decomposition arguments of Madiman, Nayar and Tkocz, Section IV, Steps I, III and IV. Remove the cutoff by truncation and variance restoration.
3. Extend the rescaled family continuously to the closed parameter square. The edges $t=0$ and $p=0$ give the uniform law. Use compactness and Lemma 3 to send the perturbed maximizers to that law. Retain the squared distance term until after division by the perturbation size to obtain uniqueness.

## Comparing the two intervals

**Lemma 5 (`lem:F`).** Prove monotonicity of the periodized Gaussian on $[0,v]$ and the two identities (37). These require Poisson summation, Jacobi's triple product in two forms, the harmonic mean value property and the Fourier sums at $0,\pi$ (DLMF 20.7.32, 20.5.9, 25.12.8). Justify averaging and differentiating the series. Use (38) to integrate the derivative bounds in (35), retaining the strict lower bound also as $z\to\infty$. Prove the loss estimate (36).

**Proposition 6 (`prop:support`).** Preserve the full hypotheses on the symmetric unimodal density. For finite $c$, assume an absolutely continuous, nondecreasing potential on $[0,c]$ and prove equimeasurability and the two concentration comparisons (40) for the rearranged output residue. Use data processing, Wang and Madiman's relative entropy rearrangement inequality at order one, Lemma 5 and (28) to get (41). For infinite $c$, use the output directly under the Lipschitz and finite second moment hypotheses. Apply Fubini in (42), then Pinsker's inequality and completion of the square to obtain (39).

**Lemma 7 (`lem:drop`).** Derive (43) by conditioning the first arrival on the Poisson count. Establish the truncated moment identities and the conditional survival function. For the second bound, group the contributions at counts $2,3,4,6$ before bounding the remaining terms.

**Proposition 8 (`prop:high`).** When $2\lambda\lVert R\rVert_3\ge\gamma$, combine Minkowski's inequality and Lemma 7 in (44), passing to $p=1$ by a limit. Bound (45) using Proposition 6. Compare both the cost and its product with $\lambda v^2$ at $w=\lVert R\rVert_3$. Lemma 5 then gives strictness in (33).

**Lemma 9 (`lem:peak`).** Prove (46). For $0<t\le1/2$, use (18), (24) and (29) with the peak-matched test density. Pair the second derivatives at equal displacements in (48). The linear Taylor term averages to zero. Justify (49) by the finite third moment, bound both one-sided remainders and sum over residues modulo two to obtain (47).

**Proposition 10 (`prop:low`).** When $2\lambda\lVert R\rVert_3\le\gamma$, split at $t=1/2$. For $t\ge1/2$, use (8), (15), (20), (22) and (36) to show that (50) exceeds the residue loss. For $t\le1/2$, use Lemma 9 and both upper bounds in (35) to control the width cost and its product with the Taylor error. Prove their sum is strictly less than $tr$. Certify all scalar estimates by exact inequalities.

## Closing the argument — Theorem 1 (`thm:cap`)

Propositions 8 and 10 cover the whole reduced family, including the common boundary. Apply Lemma 4 and recover (10) using (8)–(9) and attainment. Choose the unique multiplier from Lemma 3. The strict comparison holds even after taking the supremum over inputs. For every nonuniform competitor,

$$
C(u,f_Z)\le \lambda u+J_\lambda(f_Z)<\lambda u+J(\lambda v^2)=C(u,v).
$$

Uniformity gives equality in (4) by equality of laws. Record the translation corollary, the high-power comparison (5) from (3) and Gaussian inputs, and the finite-power and limiting gains over Gaussian noise separately.

For final verification, match each numbered result to a checked Lean declaration. Discharge every external step used above by an imported proof or a local proof. Review the types for extra hypotheses as well as the transitive axiom dependencies.
