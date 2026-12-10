# Dependencies

Lean 4.35.0 and the exact public package revisions are recorded below and
in the lockfiles. The bundled companion libraries retain their namespaces,
declaration names and module imports. They are resolved through relative
Lake paths. All transitive companion inputs are bundled, including the
Hermitian-matrix compatibility source in `orbital-beta/compat/random-entire`.

| Bundled directory | Mathematical role |
| --- | --- |
| `vendor/isde` | Feller kernels, C₀ norm continuity, Haar orbital identities and matrix spectral semigroups. |
| `vendor/det-structures` | Ordered countable Cauchy–Binet and determinantal kernel constructions. |
| `vendor/exact-sol-ips` | Ordered Andréief and continuous determinant integration. |
| `vendor/laguerre-intertwinings` | Polynomial moment determinacy and exponential-moment transfer. |
| `vendor/orbital-beta` | Orbital distributions, interlacing and the Hermitian-matrix compatibility package. |
| `vendor/matrix-bougerol` | Matrix probability and stochastic calculus interfaces. |
| `vendor/interlacing-diffusions` | Measure and diffusion kernel infrastructure. |
| `vendor/hua-pickrell-diffusions` | Hermitian spectral and orbital measure interfaces. |
| `vendor/inverse-wishart` | Matrix probability infrastructure. |
| `vendor/cauchy-moments` | Hermitian coordinates and spectral integration. |

Complete library source trees are included to preserve reusable declarations
and transitive module availability. The supported build entry point is the
root package. It resolves the companion packages consistently through the
root manifest. The local packages include the same external public pins.

| External public package | Revision |
| --- | --- |
| `mathlib` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `plausible` | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| `LeanSearchClient` | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| `importGraph` | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| `proofwidgets` | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| `aesop` | `4a174c490d8707121c4a9290800489f105d85e07` |
| `Qq` | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| `batteries` | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| `Cli` | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

The public dependencies are fetched from their pinned public repositories
on first setup. The local companion libraries are source inputs and
require no remote companion repository or prebuilt companion artifacts.
Each bundled library's content identifier is in its `SOURCE.json`.
Licences and attributions are recorded in
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
