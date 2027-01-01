# Proof blueprint

**Uniform Noise Maximizes Channel Capacity Among Symmetric Log-Concave Distributions**, Yihan Zhang. The current manuscript is version 11, `unif_best.tex`, SHA-256 `8eceeddd9596742314605b0f4376a1c33a1ff458303fcc8577d385eede2da369`.

Version 11 revises only the notation and exposition. All ten statements and the numbering of (1)–(50) agree with the frozen version 10, `unif_best10.tex`, SHA-256 `95c696c1e7f7eb41e52e6f3d45f238992b4856658b16f07b2bc1dfd2e6fbc7d9`.

All ten numbered statements are proved. The [index of declarations](../README.md) gives the entry point for each one. The [equation index](Equations.md) links (1)–(50) to the corresponding Lean declarations. An arrow indicates a step used downstream. In particular, Lemma 4 is an implication. Propositions 8 and 10 supply its premise.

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

## Reading the paper with Lean

Version 10 keeps the ten numbered results and the numbering of all later equations. Within Proposition 6 the labels `eqn:reflection`, `eqn:lift` and `eqn:corrections` replace version 9's `eqn:order`, `eqn:spread` and `eqn:area` respectively. The original model and target statements are unchanged.

- The paper uses $u$ for power, $v$ for the half-width with $v^2=3\sigma^2$, and $\lambda$ for the multiplier. Lean typically writes these as `u`, `v`, `l`. The uniform law uses the half-open interval. Every equality case is independent of the representative of the density.
- In (8)–(10), $\phi$ denotes the standard normal density and $f_{N_\lambda}(y)=\sqrt{2\lambda}\,\phi(\sqrt{2\lambda}\,y)$. The law of $N_\lambda$ is [`gaussianReference l`](../UnifBest/Split.lean).
- In (11) the density of $|Z|$ on the positive half-line is $2f$. Lean's `tail` integrates $f$. The factor of two cancels in $d(b)$ and $x(b)$, and both sides of (16) are divided by two. For superlevel sets the uniform random level is scaled to $(0,1)$. The two conventions give the same random radius.
- The paper cites Zhang for the input distribution function and the range of $Q_v$, Ghourchian, Gohari and Amini for uniform continuity of entropy, and Jacobi's triple product for (37). Lean proves the required instances. The scope is the paper's results and the supporting arguments they use. The cited works' broader results are background.
- In (39)–(42) the infinite-support case has its own theorems. Here the residue is the identity, $H=L=0$ and only $B$ is needed. The proof never interprets infinity as a real number. The same convention applies to (35) and (44).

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

**Lemma 3 (`lem:uniform`).** [UnifBest.uniform_channel](../UnifBest/UniformSolution.lean) proves (28), uniqueness of the positive multiplier solving the power equation, and the capacity formula. `uniform_capacity_attained` also exhibits an admissible maximizing input with the specified power and output. The proof is independent of Theorem 1.

- [Golden](../UnifBest/Golden.lean) disintegrates the joint law in output-first order, then applies the KL chain rule before converting to real quantities. [TestDensity](../UnifBest/TestDensity.lean) obtains the joint likelihood ratio against input times a positive test density. [Duality](../UnifBest/Duality.lean) treats scaling and the finite certificates used downstream. [GeneralDual](../UnifBest/GeneralDual.lean) proves the golden formula as an integral of the conditional divergences and (24) with both suprema in the extended reals. The test law may be any probability measure, and individual symbol costs can be infinite. A Gaussian test proves that the real supremum is bounded at every positive multiplier.
- [Theta](../UnifBest/Theta.lean) constructs (25), proves normalization by periodization, differentiates in the multiplier for (26), and proves convexity in (27) by comparing centered exponential sums. [UniformChannel](../UnifBest/UniformChannel.lean) proves (29) and identifies the shortfall for each input as a KL divergence to the test law.
- For the earlier uniform-channel paper, [CdfOutput](../UnifBest/CdfOutput.lean) proves the uniform-noise convolution formula for arbitrary input laws. [Attainment](../UnifBest/Attainment.lean) constructs Zhang's input CDF using one half of the periodization sum. Pairwise comparison proves monotonicity and a moving-window difference gives the target output. Finite input power follows from finite output and noise powers. This argument requires only the existence of the input law.
- [Multiplier](../UnifBest/Multiplier.lean) proves strict decrease of $Q_v$ by comparing the two test densities in both directions. The periodic log terms have identical averages. Gaussian domination proves continuity and the limit at infinity. [SmallMultiplier](../UnifBest/SmallMultiplier.lean) proves divergence at zero by showing that the mass of every bounded interval vanishes.

### Further capacity results

[TwoIntervals](../UnifBest/TwoIntervals.lean) checks the example preceding (3). For $0<2\delta<v$, the centers are $\pm\sqrt{v^2/3-\delta^2/3}$. The law is symmetric and the intervals are disjoint. Its entropy is $\log(4\delta)$. The Gaussian input bound gives `two_intervals_unbounded`. The endpoints chosen in Lean do not affect the law.

[CapacityBounds](../UnifBest/CapacityBounds.lean) proves `RegularityStatement`, both inequalities in (3), and uniqueness of the entropy minimizer. [GaussianInput](../UnifBest/GaussianInput.lean) applies the golden formula in both orders to get the Gaussian-input lower bound. [GeneralHighSNR](../UnifBest/GeneralHighSNR.lean) proves (5) and the limiting capacity difference for centered densities of finite variance and finite differential entropy. [HighSNR](../UnifBest/HighSNR.lean) deduces eventual strict optimality against each fixed nonuniform symmetric log-concave competitor.

[AsymmetricExample](../UnifBest/AsymmetricExample.lean) proves the necessity of the symmetry condition by a centered exponential law. For each $\sigma>0$ the law has variance $\sigma^2$, is log-concave and lacks a symmetry center. Its entropy is $1+\log\sigma$. Applying (5) with $e^2<8$ gives a strict advantage over uniform noise as soon as $u\ge2\sigma^2$. This calculation needs no classification of all nonsymmetric entropy minimizers.

[Split](../UnifBest/Split.lean) proves (8) and the corresponding formula with the infimum of output divergence. [Residue](../UnifBest/Residue.lean) proves (9) by data processing. [GaussianResidue](../UnifBest/GaussianResidue.lean) proves positivity via characteristic functions and a strict version of the first bound in (3) for uniform noise. [ResidueEquality](../UnifBest/ResidueEquality.lean) proves equality for the candidate output via the periodic likelihood ratio. Thus (10) is equivalent to (33) by `IsNoise.goal_iff_target`. [Localization](../UnifBest/Localization.lean) proves both strict inequalities.

## Localization — proved

**Lemma 4 (`lem:mixture`).** [UnifBest.localization](../UnifBest/Localization.lean) proves `ReducedComparison → StrictPenalizedComparison`. The assumption concerns only (30) at peak $1/2$. [ReducedFamily](../UnifBest/ReducedFamily.lean) proves existence and uniqueness for the full parameter range (31), fixing the value at any finite cutoff to the interior limit. The conclusion is strict at every positive multiplier and every nonuniform symmetric log-concave law of the given variance.

1. **Perturbation.** [ChannelConvex](../UnifBest/ChannelConvex.lean) derives convexity of the penalized capacity by data processing for KL divergence. [NoiseDistance](../UnifBest/NoiseDistance.lean) proves continuity and the exact strict convexity deficit for the squared distance to uniform. Hence (34) is strictly convex on any admissible segment with distinct endpoint laws.
2. **Continuity.** [PenalizedContinuity](../UnifBest/PenalizedContinuity.lean) uses a Gaussian test at half the multiplier to impose a common input power cutoff. [EntropyContinuity](../UnifBest/EntropyContinuity.lean) bounds the entropy difference by an $L^1$ term, a multiple of the second moments and the mass of a Gaussian envelope. [OutputEntropy](../UnifBest/OutputEntropy.lean) proves contraction under convolution and the entropy identity for every finite-power input. These estimates are uniform over the remaining inputs.
3. **Attainment.** [CompactClass](../UnifBest/CompactClass.lean) extracts a pointwise cluster point, then selects a subsequence on the rationals and the countably many discontinuities of its monotone restriction to the positive axis. Monotonicity gives convergence everywhere. [CompactAll](../UnifBest/CompactAll.lean) proves a common exponential bound at fixed variance, so dominated convergence preserves the moments and gives $L^1$ convergence. On a fixed bounded interval this yields a maximizer of (34).
4. **Decomposition.** [StraightTail](../UnifBest/StraightTail.lean) tests whether the log-density is affine after the plateau in the interior of the support. If the test fails, [SplitPotential](../UnifBest/SplitPotential.lean) and [Directions](../UnifBest/Directions.lean) construct two bounded convex functions by extending the potential with right tangents at two distinct cutoffs. Together with the constant function they are linearly independent on the interior. [ChooseDirection](../UnifBest/ChooseDirection.lean) solves the two moment constraints. [PerturbNoise](../UnifBest/PerturbNoise.lean) and [Decomposition](../UnifBest/Decomposition.lean) prove that both signs of a small variation give distinct feasible laws averaging to the original. Strict convexity rules this out at a maximizer.
5. **Passage to the limit.** [TruncateNoise](../UnifBest/TruncateNoise.lean) conditions on bounded intervals and restores the variance. The proof of `StraightTail.of_tendsto` passes the affine identity to pointwise limits wherever its strict hypotheses hold. This proves the closure needed here directly, without parametrizing the boundary of the $(t,p)$ square. [StraightComparison](../UnifBest/StraightComparison.lean) normalizes the peak and identifies every nonuniform limit with (30), allowing changes at cutoff points. Scaling transfers the strict inequality.
6. **Uniqueness.** For each $\varepsilon>0$, `IsNoise.exists_straight_ge` gives a competitor with affine log-tail whose perturbed value dominates that of the original law. If the original law matched or exceeded the uniform value, every such competitor would have at least its squared distance from uniform. Along $\varepsilon\downarrow0$ the limit would still be nonuniform and match or exceed the uniform value. This contradicts the reduced comparison.

## Comparing the two intervals

**Lemma 5 (`lem:F`) — proved.** [UnifBest.width_lemma](../UnifBest/Width.lean) proves (35) and (36), with strictness also at infinity, and monotonicity on the closed half-period.

1. [JacobiFinite](../UnifBest/JacobiFinite.lean) proves a finite product identity by the recurrence for Gaussian binomial coefficients. [JacobiLimit](../UnifBest/JacobiLimit.lean) passes to the limit under the bilateral sum and proves the logarithmic identity away from its zeros. [Jacobi](../UnifBest/Jacobi.lean) verifies both specializations.
2. [ThetaFourier](../UnifBest/ThetaFourier.lean) uses Gaussian Poisson summation. In [FourierProduct](../UnifBest/FourierProduct.lean) the harmonic mean value property cancels the oscillating factors after integration. [SpatialProduct](../UnifBest/SpatialProduct.lean) translates by odd integers and computes the integral of $\log(1+e^{-x})$ via two absolutely integrable series and the Basel sum. This gives both identities (37).
3. [Lambert](../UnifBest/Lambert.lean), [LambertDerivative](../UnifBest/LambertDerivative.lean) and [LambertBounds](../UnifBest/LambertBounds.lean) prove convergence, (38), monotonicity of the scaled derivative and the explicit constants. [WidthCalculus](../UnifBest/WidthCalculus.lean) uses the mean value theorem and splits the unbounded interval at a finite point to retain strictness.

**Proposition 6 (`prop:support`) — proved.** [Support](../UnifBest/Support.lean) proves (39) for both supports with equality of densities almost everywhere. The [bounded noise](../UnifBest/BoundedNoise.lean) and [test-density](../UnifBest/BoundedTest.lean) lemmas require no log-concavity. The proof uses the same dual test in the paper and in Lean.

- [ShiftOrder](../UnifBest/ShiftOrder.lean) proves `reflection_identity` (40) for any measure-preserving involution with the two product integrals finite. The sign follows from the opposite orders of the two factors as functions of radius. `shift_order` and `shift_order_real` apply it on the circle and the line.
- Write $K=\log\Theta_{\lambda,c}$ and $L=\lambda y^2+K$. On $[0,c]$ take $B(0)=H(0)=0$, $B'=[V'-2\lambda y]_+$ and $H'=[V'-B'+K']_+$. [SupportPotential](../UnifBest/SupportPotential.lean) constructs (42) and proves that $B,H,L-H,V-B-H$ and $B+H-V-K$ are nondecreasing. This uses Lemma 5 and convexity of $L$.
- Tilt the original density on a period by $e^{B+H}$ and lift to the line as in (41). [ResidueTilt](../UnifBest/ResidueTilt.lean) multiplies the optimal uniform-channel output by $2c\,w(|[y]_c|)$, so the conditional probabilities on each residue class remain those of the Gaussian. The logarithm of this test plus the quadratic is nondecreasing in the absolute residue. [Reflection](../UnifBest/ShiftOrder.lean) shows its expectation is smallest at zero shift. Thus the [dual certificate](../UnifBest/ShiftCertificate.lean) only needs the cost at zero.
- The [normalization estimate](../UnifBest/TiltCost.lean) uses the supporting-line form of Jensen's inequality and Hoeffding's lemma for $B$. The range of $B$ gives exactly the squared integral in (39) divided by eight. The expectations of $H$ under the tilted weight and of $L-H$ under the original density are at most their respective uniform averages. Their sum is at most $J(\lambda c^2)$. See [SupportFinite](../UnifBest/SupportFinite.lean).
- On the entire line [SupportInfinite](../UnifBest/SupportInfinite.lean) uses just $B$. The Lipschitz hypothesis makes its derivative vanish outside a bounded interval. A shift again increases the expected potential.

**Lemma 7 (`lem:drop`) — proved.** [Truncated](../UnifBest/Truncated.lean) realizes the exponential waiting time as $-\log r$ for a uniform level $r$ and integrates its survival function. This accounts for the atom at the cutoff. [DropSeries](../UnifBest/DropSeries.lean) multiplies through by the normalizing factor and compares the exponential series two indices apart. For the second bound it keeps the terms through count six, giving the polynomial $105-11b-b^2+b^4/48$ from the paper. [UnifBest.truncated_drop_of_survival](../UnifBest/Drop.lean) transports both inequalities (43) to any probability space with the stated survival function.

**Proposition 8 (`prop:high`) — proved.** [ExponentialTail](../UnifBest/ExponentialTail.lean) proves the length formula in (32) for a density of the stated form and the rate identity (46). [Widths](../UnifBest/Widths.lean) expands the cube of $R$ and applies the moment inequalities to obtain $\lVert R\rVert_3 \le 1-t+t\lVert T\rVert_3$. [Gain](../UnifBest/Gain.lean) proves the scalar inequality in (44), including a direct proof at $p=1$. [TriangleIntegral](../UnifBest/TriangleIntegral.lean) evaluates the integral in (45) and [Triangle](../UnifBest/Triangle.lean) bounds its cost strictly in the high multiplier range.

[IsNoise.high_multiplier](../UnifBest/Support.lean) combines the two cases of [High](../UnifBest/High.lean) with the specialization of (39) to the piecewise linear potential in [ExponentialSupport](../UnifBest/ExponentialSupport.lean). Both include the boundary $2\lambda\lVert R\rVert_3=\gamma$. The finite case derives $v<c$ from positive gain.

**Lemma 9 (`lem:peak`) — proved.** [Peak](../UnifBest/Peak.lean) proves (47) for every positive multiplier and $0<t\le 1/2$.

1. [PeakTest](../UnifBest/PeakTest.lean) rewrites the test with matching peak as an average over levels. [Curvature](../UnifBest/Curvature.lean) proves nonnegativity, periodicity and the exact integral in (48). [WindowTaylor](../UnifBest/WindowTaylor.lean) handles both signs of the displacement.
2. [RadiusVariance](../UnifBest/RadiusVariance.lean) proves the centered second moment identity and the finite third moment used by [IntegratedRemainder](../UnifBest/IntegratedRemainder.lean) to exchange the two integrals. The mean radius is one, cancelling the linear term in (49).
3. [OneSided](../UnifBest/OneSided.lean) bounds both one-sided second moments, including the atom at the finite cutoff. [RemainderBound](../UnifBest/RemainderBound.lean) uses the signed difference and the periodic curvature to obtain the constant in (47).

**Proposition 10 (`prop:low`) — proved.** [TailParameters](../UnifBest/TailParameters.lean) identifies the right slope, excess variance and entropy. [LowLarge](../UnifBest/LowLarge.lean) proves the entropy gap (50). Putting $x=\sqrt t$ gives the convex function $x^{-3}+3x+2x^3$, bounded by its endpoint values. Thus $\rho\le5p/3$. The exponential estimate gives a loss at most $16p^2/225\le4r/45<r/10$. [LowSmall](../UnifBest/LowSmall.lean) controls the two costs and their product using $M=25tr/32$ for smaller tail masses. [Low](../UnifBest/Low.lean) proves the comparison for $t\ge1/2$ and supplies the implication from (47) for $t\le1/2$. [Peak](../UnifBest/Peak.lean) discharges (47) and proves `IsNoise.low_multiplier` and `reduced_comparison`, covering both endpoints and the shared boundary of the multiplier ranges.

## Closing the argument — Theorem 1 (`thm:cap`)

[UnifBest.capacity_of_strict_penalized](../UnifBest/UniformSolution.lean) proves the last implication from `StrictPenalizedComparison` to the original `CapacityStatement`. It chooses the unique multiplier from Lemma 3, uses $C(u,f_Z) \le \lambda u + J_\lambda(f_Z)$, and keeps strictness after taking the supremum. [UnifBest.capacity_theorem](../UnifBest/Localization.lean) supplies the strict comparison from `localization reduced_comparison`. Its type is the original `CapacityStatement`. In particular, the comparison is strict against the Laplace law despite its equality in Theorem 2.

[Translation](../UnifBest/Translation.lean) proves that translating the noise preserves capacity and that the maximizers with arbitrary symmetry center are exactly the translates of the uniform law. [GaussianGain](../UnifBest/GaussianGain.lean) proves the capacity formula for the Gaussian channel and identifies the largest gain over it. The gain is strictly below $\tfrac12\log(\pi e/6)$ at every finite positive power and tends to this value as the power grows.

## Checking the formalization

[Audit.lean](../Audit.lean) type-checks both main results, the localization implication and the regularity result, prints the axiom dependencies of the principal proofs and checks all project declarations, including private ones. [check.sh](../check.sh) verifies the module list, treats warnings as errors and replays every project module through Lean's kernel. The table in the [README](../README.md) links each numbered statement to its proof.

The optional [paper check](../check-paper.py) matches the source digest above, the labels and numbering of the compiled paper, and the Lean references in [Equations.md](Equations.md). It detects a change of revision or an unresolved reference. The comparison of the mathematics is independent of this check.
