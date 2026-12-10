# Verification report

## Historical compiled evidence

The retained [verification excerpts](verification/evidence/historical-comparator.log)
record successful checks on 6 December 2026 with Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Historical check | Recorded exit | Scope |
| --- | ---: | --- |
| Ordinary build | 0 | 4,745 Lake jobs completed against the locked dependencies. |
| Solution build and transitive axiom audit | 0 | 1,619 project and solution declarations, including all 13 solution wrappers, used only `propext`, `Classical.choice` and `Quot.sound`. |
| Native sandboxed Comparator | 0 | All 13 challenge targets matched and Lean's default kernel accepted the solution export. |
| Native sandboxed Comparator with Nanoda | 0 | All 13 targets matched and both Nanoda and Lean's default kernel accepted the solution export. |
| Ordinary module kernel replay | 0 | `GatewayChecks.Solution` replayed against its imports. |

The [launcher evidence](verification/evidence/historical-launchers.log)
also records unsuccessful sandbox startup attempts. User-namespace setup
first failed under a command wrapper. A native launch then failed because
`/run/user` was absent. An outer temporary mount namespace supplied it,
after which the sandboxed checks succeeded. No all-checker paranoid
verdict is recorded.

The retained log is an existing excerpt that omits repeated dependency
warnings and hints. Its historical commands and module paths are preserved.
Its SHA-256 digest is recorded in the package inventory. Full preparation
records are excluded from this source package.

## Packaged-source checks

Only lightweight checks were performed on this package. Executable token
streams were compared to the exact source inputs using a lexer handling
nested comments, strings, character literals and quoted identifiers.
The main theorem statements, definitions and proofs are preserved. The
comparator theorem names and configurations are preserved. Comparator
sources moved beneath `comparators/` while keeping their Lean module
names. All required companion source and transitive companion packages
are local dependencies with unchanged executable mathematical content.

File inventory and hashes, the 13 exact challenge and solution signatures,
the isolated challenge-placeholder policy, public dependency pins,
local dependency paths, available import modules, documentation links,
and public-content scans were checked.

## Evidence boundary

The historical verdicts cover the mathematical source and configurations
from which this package is derived. They cover the original dependency
resolution and compiled artifacts. Packaging changes relative source roots,
dependency configurations, comment text, and verification entry points.
No fresh clean build, Comparator execution or standalone kernel export
was performed on this packaged snapshot. Those historical verdicts therefore
do not certify the new local dependency resolution. The source and
configuration inventory in `verification/source.json` and
`verification/files.sha256` identifies this exact package.

The scripts in [VERIFICATION.md](VERIFICATION.md) reproduce the compiled
checks on the bundled layout. Full process-law and matrix-density scope
limitations remain as stated in [CORRESPONDENCE.md](CORRESPONDENCE.md).
