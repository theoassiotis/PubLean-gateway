# Verification

Lean 4.35.0 is specified in `lean-toolchain`. Public package revisions
are pinned in the manifests. The source snapshot is identified by the
content digest in `verification/source.json`.

Python 3.11 or newer is required for the source checks.

## Source checks

```bash
python3 verification/check.py
```

This checks the file inventory, SHA-256 hashes, executable Lean token
contracts, exact challenge signatures, configuration names, permitted
axioms, local dependency closure, import availability and documentation
links. Challenge proof placeholders are permitted only in the designated
challenge file and are excluded from production checks.

## Compiled checks

```bash
bash scripts/verify.sh
bash scripts/verify-comparator.sh
bash scripts/verify-comparator.sh --independent
```

The first command builds the library and checks statement consumers and
the transitive axiom closure. If the public Mathlib artifact cache is
unavailable, the same compiled checks can be run from pinned dependency
sources with:

```bash
lake --no-cache build
lake --no-cache build GatewayChecks.Solution
lake env lean -DautoImplicit=false verification/Check.lean
```

The permitted axioms are `propext`,
`Classical.choice`, and `Quot.sound`. It rejects a challenge import
in the solution audit.

Comparator compares the named statements, checks their axiom closure
and submits the solution export to Lean's kernel. The independent
configuration also uses Nanoda. The 13 targets are listed in
`verification/statements.json`. Trusted challenge imports are
`LeanGateway.Statements`, its concrete kernel and chamber modules,
and Mathlib. The challenge imports no theorem proofs of these targets.

Linux, Bubblewrap and usable user namespaces are required for Comparator.
The scripts retain module names `GatewayChecks.Challenge` and
`GatewayChecks.Solution`. The source root is `comparators/`, so their
files reside under `comparators/GatewayChecks/`.

A Linux host missing `/run/user` can supply it in an ephemeral outer
mount namespace. From the repository root, after dependencies are
available, run

```bash
bwrap --unshare-all --die-with-parent \
  --ro-bind / / --bind "$PWD/.lake" "$PWD/.lake" \
  --dev /dev --proc /proc --tmpfs /run --dir /run/user --tmpfs /tmp \
  --setenv TMPDIR /tmp --chdir "$PWD" -- bash scripts/verify-comparator.sh
```

Comparator still applies its own inner sandbox. The outer namespace is
offline and binds only the build directory writable. On hosts that mask
user namespace setup inside another command wrapper, use a native Linux
launch permitted by that host.

See [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) for the checks actually
completed and the limits of the historical evidence.
