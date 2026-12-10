# Laguerre gateways in Lean

Lean 4 formalisation of the kernel and ensemble results in Sections 1–2 of
*On a gateway between the Laguerre process and dynamics on partitions*,
arXiv:1903.01265v2 (15 February 2020).

The library proves Propositions 1.2, 1.3, 1.7, 1.10 and 1.12, Theorems
1.4 and 1.8, the two time-one identities and commutation in Remark 1.6,
and invariant probability uniqueness in Remark 1.11. It includes the
partition-coordinate bijection and both Poisson-link determinant formulas.
The scalar gamma–Poisson and birth–death intertwinings are lifted to
ordered chambers by Andréief and countable Cauchy–Binet identities.

The formalisation uses Lean 4.35.0 and exactly pinned public dependencies.
Companion mathematical source is bundled under `vendor/`.
`import LeanGateway` exposes the results.

```bash
lake build
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh
bash scripts/verify-comparator.sh --independent
```

The Python command requires Python 3.11 or newer and performs lightweight source checks. The shell commands
perform compiled verification and can take substantially longer. Comparator
requires Linux and working Bubblewrap user namespaces.

- [Correspondence and scope](CORRESPONDENCE.md)
- [Corrections and alternative arguments](CORRECTIONS.md)
- [Dependencies](DEPENDENCIES.md)
- [Verification commands](VERIFICATION.md)
- [Verification evidence and limitations](VERIFICATION_REPORT.md)
- [References](REFERENCES.md)
- [Third-party notices](THIRD_PARTY_NOTICES.md)

The ordered transition kernels and invariant laws are formalised.
Brownian SDE identification, simultaneous pathwise noncollision and the
matrix-entry equilibrium density identification remain outside that coverage.
Section 3 is excluded.

Licensed under the [Apache License 2.0](LICENSE). Bundled notices and
attributions are retained as described in THIRD_PARTY_NOTICES.md.
