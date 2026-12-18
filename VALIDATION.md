# Package validation

## Public protected-build follow-up — 17 December 2026

The first full Palomar reusable-workflow run on the public repository passed
source preparation and failed at the Solution build because two quoted dotted
keys in `lakefile.toml` became single-component Lean option names. The options
now use unquoted dotted TOML keys, matching the hierarchical names passed by
the earlier custom build driver. A static check guards this configuration.
The Lean proof sources and theorem statements are unchanged by this fix.

Run: https://github.com/FloatingRobotHead/TameIntrexagon/actions/runs/50199928448

The checks below are the historical package checks. For the protected-build
result at a published commit, consult that commit's Palomar mechanical
preflight run and its mechanical report. This note does not assert that a
later protected run has passed.

Prepared 16 December 2026. This record concerns this source package, not an
earlier archive and not a Palomar registration.

## Completed checks

- All **1195 packaged Lean modules** compiled with Lean 4.36.0, including
  the standalone Challenge and the Solution adapters. Compilation used the
  committed Mathlib revision. Each final source hash and object hash is recorded
  in `validation/build.json`; cached successes were reused only when the source
  and dependency-object hashes matched. Per-module diagnostics are retained.
- The axiom audit covers all eight submitted declarations.
- Fresh exports of this package's Challenge and Solution passed Comparator's
  statement/definition comparison, allowed-axiom check, and Lean-kernel replay.
- A negative control changed only total curvature by adding one inside the
  polygonal contribution. Comparator rejected it at
  `PalomarTame.Curvature.totalCurvature`, as expected.
- The same fresh solution export was accepted by **con-ron in verified mode**,
  an independent kernel implementation bundled with this Lean toolchain.
- Static package checks and the published formalization.yaml JSON Schema passed.

| Run | Exit code | Seconds |
|---|---:|---:|
| axiom-audit | 0 | 1.33 |
| challenge-export | 0 | 7.524 |
| solution-export | 0 | 32.176 |
| comparator | 0 | 273.276 |
| negative-build | 0 | 8.3 |
| negative-export | 0 | 5.41 |
| negative-comparator | 1 | 18.679 |
| con-ron | 0 | 105.07 |

The negative Comparator exit of 1 is the expected successful control outcome.
Full outputs are in `validation/`. Export hashes and commands are included;
large NDJSON exports and compiled objects are excluded from the source package
and can be regenerated with the supplied scripts.

## Execution limits

**Comparator ran in export-only mode with `--inadvisably-no-sandbox`.** The
host rejected sandbox network-namespace startup with:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

This is not a successful protected source-build test. The proof exports were
generated from this package's freshly rebuilt local objects, and the export
checks were successful, but Palomar must perform its own protected build and
verification. The bounded-parallelism driver was used for the full compilation;
the ordinary `lake build` command was not separately used for a second rebuild.
The schema and static checks are not the complete Palomar intake or editorial
review. No independent human peer review, novelty certification, or Palomar
registration is claimed.

## Package facts

- 256 Challenge lines, 10931 bytes.
- Eight intended Challenge proof holes; no proof admissions found in solution
  source. The allowed axioms are `propext`, `Quot.sound`, `Classical.choice`.
- Every source uses `module`; the longest source has 4850 lines.
- The two submission modules contain identical statement-definition text.
- The solution imports no Challenge module.
- Lean 4.36.0; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- 860 source files received module-format conversion. Additional compatibility
  adjustments affect 12 files and are recorded in
  `provenance/compatibility.patch`: `SweepEndpointList.lean`, `PlaneInv.lean`, `PlaneObserver.lean`, `PlaneSide.lean`, `AuxAmbientRegular.lean`, `FlatLimitBoundary.lean`, `RankFrame.lean`, `ShapeBoundary.lean`, `GridSlices.lean`, `SweepTripleLabels.lean`, `CylinderScale.lean`, `Tame/Affine.lean`.
  These adjustments address visibility or explicit imports; the rebuilt proofs
  remain subject to kernel checking.
- The original PDF and TeX manuscript are preserved byte-for-byte.

The prior Comparator report is retained as historical provenance and is not
substituted for these new checks. The metadata currently uses Gabriel Aiden and
Apache-2.0; review those publication details before uploading.
