# Proof blueprint

**Uniform Noise Maximizes Channel Capacity Among Symmetric Log-Concave Distributions**, Yihan Zhang. The reference is version 9 of `unif_best.tex`, SHA-256 `779f8756ee87122bc9390c4317e2c209996cf2e0294eb12ede7dd83cf3d784a0`.

Theorem 2, Lemmas 3, 5, 7 and 9, and Propositions 6, 8 and 10 are complete. Lemma 4 and Theorem 1 are open. Numbers and labels refer to the manuscript. An arrow indicates a step used downstream. In particular, Lemma 4 is an implication. Propositions 8 and 10 supply its premise.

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

## The uniform channel — proved

**Lemma 3 (`lem:uniform`).** [UnifBest.uniform_channel](../UnifBest/UniformSolution.lean) proves (28), uniqueness of the positive multiplier solving the power equation, and the capacity formula. `uniform_capacity_attained` also exhibits an admissible maximizing input with the specified power and output. The open proposition `CapacityStatement` is not used as a premise.

- [Golden](../UnifBest/Golden.lean) disintegrates the joint law in output-first order, then applies the KL chain rule before converting to real quantities. [TestDensity](../UnifBest/TestDensity.lean) obtains the joint likelihood ratio against input times a positive test density. [Duality](../UnifBest/Duality.lean) proves (23)–(24) for the quadratic-log-growth tests used here, with a separate certificate version for a finite upper bound on symbol costs. A Gaussian test proves that the real supremum is bounded at every positive multiplier.
- [Theta](../UnifBest/Theta.lean) constructs (25), proves normalization by periodization, differentiates in the multiplier for (26), and proves convexity in (27) by comparing centered exponential sums. [UniformChannel](../UnifBest/UniformChannel.lean) proves (29) and identifies the shortfall for each input as a KL divergence to the test law.
- For the earlier uniform-channel paper, [CdfOutput](../UnifBest/CdfOutput.lean) proves the uniform-noise convolution formula for arbitrary input laws. [Attainment](../UnifBest/Attainment.lean) constructs Zhang's input CDF using one half of the periodization sum. Pairwise comparison proves monotonicity and a moving-window difference gives the target output. Finite input power follows from finite output and noise powers. This argument requires only the existence of the input law.
- [Multiplier](../UnifBest/Multiplier.lean) proves strict decrease of $Q_v$ by comparing the two test densities in both directions. The periodic log terms have identical averages. Gaussian domination proves continuity and the limit at infinity. [SmallMultiplier](../UnifBest/SmallMultiplier.lean) proves divergence at zero by showing that the mass of every bounded interval vanishes.

### Other capacity results already checked

[CapacityBounds](../UnifBest/CapacityBounds.lean) proves `RegularityStatement`, both inequalities in (3), and uniqueness of the entropy minimizer. [GaussianInput](../UnifBest/GaussianInput.lean) applies the golden formula in both orders to get the Gaussian-input lower bound. [HighSNR](../UnifBest/HighSNR.lean) proves (5), the limit of the capacity difference and eventual strict optimality against each fixed competitor.

[Split](../UnifBest/Split.lean) proves (8) and the corresponding formula with the infimum of output divergence. [Residue](../UnifBest/Residue.lean) proves (9) by data processing. [GaussianResidue](../UnifBest/GaussianResidue.lean) proves positivity via characteristic functions and a strict version of the first bound in (3) for uniform noise. [ResidueEquality](../UnifBest/ResidueEquality.lean) proves equality for the candidate output via the periodic likelihood ratio. Thus (10) is equivalent to (33) by `IsNoise.goal_iff_target`. Both strict comparisons remain open in general.

## Localization — open

**Lemma 4 (`lem:mixture`).** Parametrize (30) by $(t,p)\in(0,1]^2$ as in (31)–(32), with $p=1$ denoting infinite support. Prove the implication from (33) on this family to (33) for every nonuniform competitor.

1. [ChannelConvex](../UnifBest/ChannelConvex.lean) derives convexity of the penalized capacity by data processing for KL divergence. [NoiseDistance](../UnifBest/NoiseDistance.lean) gives a uniform bound, continuity and the strict convexity deficit of the squared distance. [ScaleCapacity](../UnifBest/ScaleCapacity.lean) handles dilations up to almost-everywhere equality. Use Theorem 2 to bound density peaks and obtain the minimum entropy bound in (3) via (7). Combine this with Gaussian maximum entropy to restrict the power uniformly. Apply the entropy continuity result of Ghourchian, Gohari and Amini, Theorem 1, together with $L^1$ contraction under convolution.
2. On bounded support, formalize the compactness and decomposition arguments of Madiman, Nayar and Tkocz, Section IV, Steps I, III and IV. Remove the cutoff by truncation and variance restoration.
3. Extend the rescaled family continuously to the closed parameter square. The edges $t=0$ and $p=0$ give the uniform law. Use compactness and Lemma 3 to send the perturbed maximizers to that law. Retain the squared distance term until after division by the perturbation size to obtain uniqueness.

## Comparing the two intervals

**Lemma 5 (`lem:F`) — proved.** [UnifBest.width_lemma](../UnifBest/Width.lean) proves (35) and (36), with strictness also at infinity, and monotonicity on the closed half-period.

1. [JacobiFinite](../UnifBest/JacobiFinite.lean) proves a finite product identity by the recurrence for Gaussian binomial coefficients. [JacobiLimit](../UnifBest/JacobiLimit.lean) passes to the limit under the bilateral sum and proves the logarithmic identity away from its zeros. [Jacobi](../UnifBest/Jacobi.lean) verifies both specializations.
2. [ThetaFourier](../UnifBest/ThetaFourier.lean) uses Gaussian Poisson summation. In [FourierProduct](../UnifBest/FourierProduct.lean) the harmonic mean value property cancels the oscillating factors after integration. [SpatialProduct](../UnifBest/SpatialProduct.lean) translates by odd integers and computes the integral of $\log(1+e^{-x})$ via two absolutely integrable series and the Basel sum. This gives both identities (37).
3. [Lambert](../UnifBest/Lambert.lean), [LambertDerivative](../UnifBest/LambertDerivative.lean) and [LambertBounds](../UnifBest/LambertBounds.lean) prove convergence, (38), monotonicity of the scaled derivative and the explicit constants. [WidthCalculus](../UnifBest/WidthCalculus.lean) uses the mean value theorem and splits the unbounded interval at a finite point to retain strictness.

**Proposition 6 (`prop:support`) — proved.** [Support](../UnifBest/Support.lean) proves (39) for both supports with equality of densities almost everywhere. The [bounded noise](../UnifBest/BoundedNoise.lean) and [test-density](../UnifBest/BoundedTest.lean) lemmas require no log-concavity. A direct dual argument proves the same conclusion. The separate rearrangement identities (40)–(42) in the manuscript are bypassed.

- Write $K=\log\Theta_{\lambda,c}$ and $L=\lambda y^2+K$. On $[0,c]$ take $B(0)=H(0)=0$, $B'=[V'-2\lambda y]_+$ and $H'=[V'-B'+K']_+$. [SupportPotential](../UnifBest/SupportPotential.lean) proves that $B,H,L-H,V-B-H$ and $B+H-V-K$ are nondecreasing. This uses Lemma 5 and convexity of $L$.
- Tilt the original density on a period by $e^{B+H}$ and lift to the line with the [uniform conditional density on each residue](../UnifBest/ResidueTilt.lean). The logarithm of this test plus the quadratic is nondecreasing in the absolute residue. [Reflection](../UnifBest/ShiftOrder.lean) shows its expectation is smallest at zero shift. Thus the [dual certificate](../UnifBest/ShiftCertificate.lean) only needs the cost at zero.
- The [normalization estimate](../UnifBest/TiltCost.lean) follows by an exponential tangent and Hoeffding's lemma for $B$. The range of $B$ gives exactly the squared integral in (39) divided by eight. The expectations of $H$ under the tilted weight and of $L-H$ under the original density are at most their respective uniform averages. Their sum is at most $J(\lambda c^2)$. See [SupportFinite](../UnifBest/SupportFinite.lean).
- On the entire line [SupportInfinite](../UnifBest/SupportInfinite.lean) uses just $B$. The Lipschitz hypothesis makes its derivative vanish outside a bounded interval. A shift again increases the expected potential.

**Lemma 7 (`lem:drop`) — proved.** [Truncated](../UnifBest/Truncated.lean) realizes the exponential waiting time as $-\log r$ for a uniform level $r$ and integrates its survival function. This accounts for the atom at the cutoff. [DropSeries](../UnifBest/DropSeries.lean) multiplies through by the normalizing factor and compares the exponential series two indices apart. For the second bound it keeps the terms through count six, giving the polynomial $105-11b-b^2+b^4/48$ from the paper. [UnifBest.truncated_drop_of_survival](../UnifBest/Drop.lean) transports both inequalities (43) to any probability space with the stated survival function.

**Proposition 8 (`prop:high`) — proved.** [ExponentialTail](../UnifBest/ExponentialTail.lean) proves the length formula in (32) for a density of the stated form and the entropy identity (46). [Widths](../UnifBest/Widths.lean) expands the cube of $R$ and applies the moment inequalities to obtain $\lVert R\rVert_3 \le 1-t+t\lVert T\rVert_3$. [Gain](../UnifBest/Gain.lean) proves the scalar inequality in (44), including a direct proof at $p=1$. [TriangleIntegral](../UnifBest/TriangleIntegral.lean) evaluates the integral in (45) and [Triangle](../UnifBest/Triangle.lean) bounds its cost strictly in the high multiplier range.

[IsNoise.high_multiplier](../UnifBest/Support.lean) combines the two cases of [High](../UnifBest/High.lean) with the specialization of (39) to the piecewise linear potential in [ExponentialSupport](../UnifBest/ExponentialSupport.lean). Both include the boundary $2\lambda\lVert R\rVert_3=\gamma$. The finite case derives $v<c$ from positive gain.

**Lemma 9 (`lem:peak`) — proved.** [Peak](../UnifBest/Peak.lean) proves (47) for every positive multiplier and $0<t\le 1/2$.

1. [PeakTest](../UnifBest/PeakTest.lean) rewrites the test with matching peak as an average over levels. [Curvature](../UnifBest/Curvature.lean) proves nonnegativity, periodicity and the exact integral in (48). [WindowTaylor](../UnifBest/WindowTaylor.lean) handles both signs of the displacement.
2. [RadiusVariance](../UnifBest/RadiusVariance.lean) proves the centered second moment identity and the finite third moment used by [IntegratedRemainder](../UnifBest/IntegratedRemainder.lean) to exchange the two integrals. The mean radius is one, cancelling the linear term in (49).
3. [OneSided](../UnifBest/OneSided.lean) bounds both one-sided second moments, including the atom at the finite cutoff. [RemainderBound](../UnifBest/RemainderBound.lean) uses the signed difference and the periodic curvature to obtain the constant in (47).

**Proposition 10 (`prop:low`) — proved.** [TailParameters](../UnifBest/TailParameters.lean) identifies the right slope, excess variance and entropy. [LowLarge](../UnifBest/LowLarge.lean) proves the entropy gap (50) and controls the loss with an exponential bound on the Lambert series. [LowSmall](../UnifBest/LowSmall.lean) proves the two-cost estimate for smaller tail masses. [Low](../UnifBest/Low.lean) proves the comparison for $t\ge1/2$ and supplies the implication from (47) for $t\le1/2$. [Peak](../UnifBest/Peak.lean) discharges (47) and proves `IsNoise.low_multiplier` and `reduced_comparison`, covering both endpoints and the shared boundary of the multiplier ranges.

## Closing the argument — Theorem 1 (`thm:cap`)

[UnifBest.capacity_of_strict_penalized](../UnifBest/UniformSolution.lean) proves the last implication from `StrictPenalizedComparison` to the original `CapacityStatement`. It chooses the unique multiplier from Lemma 3, uses $C(u,f_Z) \le \lambda u + J_\lambda(f_Z)$, and keeps strictness after taking the supremum. The remaining task is to prove (33) by applying Lemma 4 to Propositions 8 and 10, including their common boundary. The translation corollary and the separate statements about the gain over Gaussian noise also need to be recorded.

For final verification, match each numbered result to a checked Lean declaration. Discharge every external step used above by an imported proof or a local proof. Review the types for extra hypotheses as well as the transitive axiom dependencies.
