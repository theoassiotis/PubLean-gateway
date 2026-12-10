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

Initial packaging performed only lightweight checks. The later clean Cloud
build is recorded below. Executable token streams were compared to the exact source inputs using a lexer handling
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
Those historical verdicts do not certify the packaged local dependency
resolution. The clean build below separately checks compilation, the recorded
types and transitive axioms with that resolution. It is not a new Comparator
or standalone kernel-export verdict. The source and configuration inventory
in `verification/source.json` and `verification/files.sha256` identifies
the package.

The scripts in [VERIFICATION.md](VERIFICATION.md) reproduce the compiled
checks on the bundled layout. Full process-law and matrix-density scope
limitations remain as stated in [CORRESPONDENCE.md](CORRESPONDENCE.md).


## Clean Cloud build — 10 December 2026

Tested source commit: `e35f7f72df6cecc583d35a1a0d30966be1dc4db1`.
The checkout was cloned from that uploaded commit with no root or bundled
companion compiled artifacts. All companion sources and relative paths came
from this package; no private companion checkout or prebuilt companion artifact
was used. All nine public dependency revisions matched the root lockfile.
The source files remained unchanged throughout the build.

Environment: Linux 6.18.64 x86_64, Python 3.12.14.
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release).
`LEAN_NUM_THREADS=2`; toolchain and cache storage were isolated for this build.

The standard `lake exe cache get` attempt exited 1: the network proxy denied
`cache.mathlib.org` with HTTP CONNECT 403. Zero cache files were downloaded.
The required Lean dependency modules were subsequently compiled from their pinned
sources using Lake's `--no-cache` option. Dependency and toolchain pins were
not changed.

| Command | Exit | Elapsed |
| --- | ---: | ---: |
| `lake --no-cache build` | 0 | 6075.834 s |
| `lake --no-cache build GatewayChecks.Solution` | 0 | 8.649 s |
| `lake env lean -DautoImplicit=false verification/Check.lean` | 0 | 6.769 s |

`python3 -B verification/check.py` also exited 0 on the uploaded sources.
It checked file hashes, lexical source contracts, all 13 challenge/solution
signature contracts, isolated challenge placeholders, public dependency pins,
local path closure, import availability and documentation links.

The compiled consumer checked the full recorded types of all 13 solution
exports. Its transitive axiom audit covered 1619 declarations
(13 solution declarations) and accepted only `propext`,
`Classical.choice` and `Quot.sound`. This does not independently compare the
mathematical statements with the paper; that scope remains in
[CORRESPONDENCE.md](CORRESPONDENCE.md).

The ordinary build emitted 141 warning messages, including
legacy files importing module-system libraries. Warnings were handled with
Lake's default error-level failure policy.

The [machine-readable record](verification/evidence/clean-build.json) records
the tested source, exact dependency revisions, commands, statuses and timings.
The [log excerpt](verification/evidence/clean-build.log) retains exact final
build summaries and the complete statement/axiom consumer output, omitting
ordinary build progress and warning messages. Historical Comparator and
launcher logs are unchanged. No new Comparator, Nanoda, standalone kernel
export/replay or Lean4Lean run was performed. No GitHub Actions run was used.

The subsequent report and evidence update changes documentation, inventory
metadata and Git ignore rules only. `.gitignore` now covers generated `.lake/`
directories inside bundled companions as well as the root build directory.
The mathematical source, toolchain, Lake configuration, dependency manifests,
comparator configurations and verification scripts are unchanged from the
tested source commit.
