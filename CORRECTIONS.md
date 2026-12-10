# Corrections, proof alternatives and scope

## C1 — Reverse gamma shape

**Printed error.** Proposition 1.2 and (9), PDF pp. 5–6, include β = 0
for a Lebesgue-density reverse kernel.

**Formulation.** The reverse density theorem requires β > 0. The forward
Poisson kernel has no shape parameter.

**Justification.** For one particle at site zero and β = 0, the density
representative is zero and loses a Dirac mass at zero. More generally a
zero site produces a zero row. These are checked by
`gammaLink_zero_of_zero_site` and `not_markov_gammaLink_zero_dim_one`
in [Kernels.lean](LeanGateway/Kernels.lean). The positive-shape main results
are unaffected. The measure-valued singular endpoint extension is excluded.

## C2 — Matrix square root and adjoint

**Printed error.** Equations (1), (29), and the stationary matrix display,
PDF pp. 3 and 14, use the square root of X²/2 and describe † as complex
conjugation.

**Formulation.** Use the positive matrix square root of X/2 and conjugate
transpose, with drifts `(β + N − 1) I` and `(β + N − 1) I − X`.

**Justification.** In dimension one the printed coefficient gives √2 X
where the particle SDE needs √(2X). The covariance contraction and right
derivatives on matrix Laplace tests match the corrected coefficient in
[WishartNoise.lean](LeanGateway/WishartNoise.lean). Matrix transition and
spectral kernel statements are proved. Brownian SDE realization and
uniqueness are separate unformalised assertions.

## C3 — Reverse action and integrand

**Printed errors.** The C₀ action in Proposition 1.2, PDF p. 6, needs the
reverse kernel for the discrete output. Its reverse normalization
calculation in Section 2 needs the power `y_j + β − 1` from (9).

**Formulation and justification.** Use `gammaLink` for that action and
the gamma density of shape site plus β. The density, normalization and
Feller statements in [Kernels.lean](LeanGateway/Kernels.lean),
[GammaLink.lean](LeanGateway/GammaLink.lean), and
[GammaFeller.lean](LeanGateway/GammaFeller.lean) implement these formulas.
They preserve the positive-shape intertwining results.

## C4 — Vandermonde cancellation

**Printed error.** The first discrete composition calculation for (11),
Section 2, requires the ratios `Δ(w)/Δ(y)` and `Δ(x)/Δ(w)` when w is
the intermediate discrete state.

**Formulation and justification.** The intermediate factor cancels before
applying countable Cauchy–Binet and Andréief. This is the argument in
[GatewayReverse.lean](LeanGateway/GatewayReverse.lean), giving the stated
kernel equality without an additional factorial.

## C5 — Uniqueness qualification

**Printed ambiguity.** Proposition 1.10 and Remark 1.11, PDF p. 8, say
unique invariant measure without a normalization qualification.

**Formulation and justification.** Uniqueness is among invariant probability
measures. Scalar multiples of an invariant measure would otherwise
contradict uniqueness. [EnsembleResults.lean](LeanGateway/EnsembleResults.lean)
proves both the discrete and continuous probability uniqueness statements.

## A1 — Boundary normalization

**Alternative proof.** Continuity of each determinant quotient alone does
not establish preservation of total mass at collisions. Finite shifted-total
fibers extend the Poisson coefficients, whose sum is one. This proves the
closed-chamber assertion in
[PoissonBoundary.lean](LeanGateway/PoissonBoundary.lean). Gamma trace
transforms give compact escape for the reverse Feller property.

## A2 — Scalar inputs and matrix Feller route

**Alternative proof.** The scalar Miclo–Patie identities are proved through
PGFs and Laplace transforms. The multi-dimensional proof retains the
determinantal lift. Affine matrix kernels are constructed from gamma and
Gaussian covariance steps and identified with the chamber transitions.
The continuous half of the time-one identity is definitional, with
separate determinant-density and spectral identifications. See
[ScalarGateway.lean](LeanGateway/ScalarGateway.lean),
[ScalarReverse.lean](LeanGateway/ScalarReverse.lean),
[WishartSemigroup.lean](LeanGateway/WishartSemigroup.lean) and
[WishartIdentificationResults.lean](LeanGateway/WishartIdentificationResults.lean).

## S1 — Limits of the process interpretation

**Scope limitation.** Fixed-time almost-sure positive simple spectra do not
establish the simultaneous path assertion (3). The code has no checked
Brownian realization or law comparison with the independently defined SDEs
(2) and (15), and no pathwise killed-chain/Doob-transform identification.
The matrix law is characterized by its affine Laplace transform and
spectral pushforward. Its equality with the entry-Lebesgue density preceding
(21) remains unformalised. These gaps qualify the process descriptions,
while the explicit kernel and ensemble identities remain proved.
