# Correspondence with the paper

Source version [arXiv:1903.01265v2](https://arxiv.org/pdf/1903.01265v2),
15 February 2020. Page references below are one-based PDF pages.
All names are in the `LeanGateway` namespace unless qualified otherwise.

| Source | Lean declaration or evidence | Verdict and actual scope |
| --- | --- | --- |
| §1.2.1, pp. 2–3, chambers and Vandermonde | `closedChamber`, `CChamber`, `CollisionFree`, `chamberVolume_map`, `vandermonde` in [Chamber](LeanGateway/Chamber.lean) | Equivalent. Finite-coordinate subtypes with product topology and inherited Borel structure. Strict order permits a single zero. Product Lebesgue is restricted and transferred to the closed chamber. |
| §1.2.2, p. 4, partitions and ordered sites | [`partition_coordinates`](LeanGateway/PartitionCoordinates.lean) | Equivalent. The bijection reverses the decreasing padded partition, then adds the zero-based index. The inverse subtracts it before reversing. |
| (8), (19), pp. 5 and 7 | [`poissonLink_determinant`, `poissonLinkScaled_determinant`](LeanGateway/PoissonAlgebra.lean) | Equivalent. On collision-free starts the Schur mass is the determinant. The scaled version has factor σ to the power minus `n.choose 2`, with σ positive. Collision starts use the continuous representative. |
| (9) and Proposition 1.2, pp. 5–6 | [`proposition12`](LeanGateway/FellerTools.lean), [`gammaLinkDensity`](LeanGateway/Kernels.lean) | Requires the positive-shape correction to the printed range. Faithful for all positive dimensions and positive reverse shape. The reverse determinant transposes the printed row and column convention, preserving its determinant. The two actions preserve the appropriate real C₀ spaces, and all rows are probabilities. |
| (5), (7), Proposition 1.3, pp. 3–6, and §2 | [`proposition13`](LeanGateway/SemigroupResults.lean), [`nonstationaryD_real_singleton`](LeanGateway/DiscreteKernelGenerator.lean) | Faithful at the determinant-kernel level for every positive dimension and shape. Zero is identity, composition is exact, and the zero-time limit is in sup norm for each C₀ function. Continuous density at positive time is a measure identity on collision-free starts. |
| (10)–(11), Theorem 1.4, p. 6 | [`theorem14`](LeanGateway/IntertwiningResults.lean) | Faithful at the kernel level. Both composition directions hold for every nonnegative time, including zero, and every start in the stated carrier. Kernel equality implies the action equalities. |
| (12)–(13), Remark 1.6, p. 6 | [`remark16`](LeanGateway/GatewayTimeOne.lean) | Faithful. Both time-one compositions hold. The stated commutation follows from (12) and the semigroup law. The continuous composition is definitional, with its independent density and matrix comparisons checked separately. |
| (16), (18), (19), Proposition 1.7, pp. 7–8, and §2 | [`proposition17`](LeanGateway/SemigroupResults.lean), [`stationaryD_real_singleton`](LeanGateway/DiscreteKernelGenerator.lean) | Faithful at the kernel level for positive dimension, shape and scale. The same strong C₀ statement applies to both semigroups. The inverse Vandermonde scaling is exactly `exp(t * n.choose 2)` for both stationary determinant formulas. |
| (20), Theorem 1.8, p. 8 | [`theorem18`](LeanGateway/ForwardResults.lean) | Faithful at the kernel level for positive dimension, shape and scale and all nonnegative times. There is one stationary gateway direction here. |
| Ordered (21)–(22), Proposition 1.10, p. 8 | [`proposition110`](LeanGateway/EnsembleResults.lean), [`laguerre`, `meixner`](LeanGateway/Kernels.lean) | Faithful in the probability sense. Both normalized measures are invariant at every time. Meixner is unique among invariant probability measures. The normalized measures use the stated squared Vandermonde weights, with product gamma density and negative-binomial masses respectively. |
| Remark 1.11, p. 8 | [`laguerre_uniqueInvariant`](LeanGateway/EnsembleResults.lean) | Proved by the stationary intertwining, uniqueness on the discrete side, and injectivity of the Poisson link on finite measures, with no support restrictions on the rival probability. Existence is already `laguerre_isInvariant` and `laguerre_isProbabilityMeasure`. |
| (23), Proposition 1.12, p. 9 | [`proposition112`](LeanGateway/EnsembleResults.lean) | Equivalent. Full measure equality with the pushed-forward Laguerre law is equivalent to the printed singleton statement on the countable discrete chamber. |
| (24), (26), (30), §2, and Remarks 1.5 and 1.9 | [`scalar_forward_gateway`](LeanGateway/ScalarGateway.lean), [`scalar_reverse_ae`](LeanGateway/ScalarReverse.lean) | Equivalent for the explicit scalar transitions. One forward result specializes at `(u,v,σ) = (1,t,1)` and `(exp(-t),1-exp(-t),σ)`. The reverse equality is almost everywhere on the positive half-line, precisely enough for equality of the measures in (11). Remarks 1.5 and 1.9 describe attribution, while Lean proves the identities directly by PGF and Laplace arguments. |
| §1.2.1, (1)–(5), §1.3.1, (14)–(16), and the §2 matrix proof including (29) | [Matrix semigroups](LeanGateway/WishartSemigroup.lean), [spectrum identities](LeanGateway/WishartIdentificationResults.lean), [noise tests](LeanGateway/WishartNoise.lean) | Partial for the process statements. Both explicitly constructed affine PSD kernels have the asserted spectrum laws for all times and starts. Corrected coefficient and drift give the checked pointwise right derivatives on PSD Laplace tests, including singular test matrices. A general generator-domain or martingale-problem statement remains missing. A Brownian realization, the corresponding SDE existence and uniqueness, and the law identification with an independently defined SDE solution are missing. |
| (3), p. 3, and the stationary noncollision assertion following (15) | [`criticalMatrixKernel_ae_interiorSpectrum`, `stationaryMatrixKernel_ae_interiorSpectrum`](LeanGateway/WishartIdentificationResults.lean) | Partial. For each fixed positive time the spectrum is almost surely strictly increasing and strictly positive, even from singular or colliding starts. The paper's simultaneous almost-sure statement for every positive time, and nonexplosion of sample paths, are separate assertions. Strict positivity at every time is not inferred. |
| (6)–(7), (17)–(18), pp. 4 and 7 | [Scalar rate derivatives](LeanGateway/DiscreteEntryGenerator.lean), [actual chamber singleton derivatives](LeanGateway/DiscreteKernelGenerator.lean) | Partial for the process interpretation. At zero the right derivatives give the entry rates and Vandermonde transformed nearest-neighbor rates, with stationary diagonal correction `+n.choose 2`. Countable kernel identities are checked. A construction or identification as the killed independent chain and its pathwise Doob transform is missing. |
| Matrix density preceding (21), p. 8 | [`centralWishart`, `centralWishart_laplace`, `centralWishart_isInvariant`, `centralWishart_map_spectrum`](LeanGateway/WishartEquilibrium.lean) | Partial. Lean defines the affine time-one law from zero, proves its transform and stationarity, and proves the ordered spectral pushforward. The identity with the matrix-entry Lebesgue density proportional to `det(H)^(β−1) exp(−Tr H)` is missing in Lean. The ordered density used in 1.10–1.12 is checked. |
| Remark 1.1, p. 5 | (8) determinant as above | Missing. The interpretation by nonintersecting Poisson paths started at different times is cited in the paper and has no checked receiving declaration. |
| Section 3, pp. 15–19 | Partition carrier and scaled link are ingredients | Missing, outside the implemented scope. Definitions 3.1–3.5, the Young bouquet boundary link and finite-face identification in 3.6, z-measures (Definition 3.7), the degenerate boundary z-measure identification in 3.8, and (34) including boundary existence, uniqueness and path regularity have no Lean implementation here. Remarks 3.9–3.11 are research directions and polynomial comparisons with no checked declarations here. |

## Conventions

The continuous carrier consists of weakly increasing nonnegative coordinates.
`CollisionFree` imposes strict order and permits a first coordinate zero.
The discrete carrier has strictly increasing natural coordinates. Partitions
are padded and reversed before adding zero-based indices. Chamber volume is
restricted coordinate Lebesgue measure. The discrete measure is counting
measure. A product `AB` of Markov operators in the paper is `B ∘ₖ A` in Lean.

`IsFellerMarkovSemigroup` requires the identity at zero, the composition
law and preservation of real C₀ functions. For each fixed C₀ test function
the zero-time convergence is uniform over initial states. The theorem makes
no claim of uniformity over the unit ball of test functions.

At collision starts the Poisson masses are Schur-polynomial representatives.
For each shifted particle total there are finitely many discrete states.
Extending the finite sum on each fiber gives the Poisson coefficients and
then normalization on the full chamber. Continuous transition laws are
identified with the spectral semigroups through C₀ tests. The quotient
determinant formula is asserted on collision-free starts.

The results have complete proofs under their displayed numeric hypotheses.
Generic lemmas about kernels and transforms have explicit mathematical
premises that the concrete constructions discharge. The main results carry
no unproved external mathematical hypotheses. Their foundational axiom
policy is described in VERIFICATION.md.

See [CORRECTIONS.md](CORRECTIONS.md) for printed errors, proof alternatives,
and limitations of the process interpretation.
