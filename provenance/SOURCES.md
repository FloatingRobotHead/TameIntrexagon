# Source provenance

The substantive source is the supplied `Intrexagon_Classical_Corollaries_Lean436_v2.zip`, SHA-256 `48837cab36254afe42ef7392c76e720a54d8168edafc0b66d88ebe9266854b93`. This package includes its 1,193 proof-library modules. The release's `ClassicalAudit.lean` driver and old compilation/replay drivers are not proof dependencies and are not copied as active modules. Their historical results are summarized in the prior report.

The original 1,157-module tame development and the later corollary development are included together. Already-module-formatted files are retained; 860 older-format files receive `module`, public imports, and an exposed public section. Compilation-driven compatibility adjustments are itemized separately. The old source hash inventory is not presented as a hash inventory for the modified package.

`Challenge.lean` and `Solution.lean` use a new `PalomarTame` namespace so that the standalone statement can coexist with the original `Tame` development without changing the latter's mathematical definitions. All copied definitions in the two submission modules are generated identically. The solution's knot adapter changes only the structure type, preserving its four fields. Each submitted theorem is an application of the corresponding original theorem.

The existing paper PDF and LaTeX source are copied byte-for-byte. The original proof-source credits, including the Apache-2.0 attribution in `Complement.lean`, are preserved. The historical upstream source identified there has not been independently authenticated during packaging.

`prior-comparator-report.md` records the earlier audit of the original endpoints. Its PASS refers to the earlier exported proof, not automatically to the modified source package. The earlier sandbox limitation remains part of that record. Current checks belong in `VALIDATION.md`.

The package carries the substantive source itself and is not a thin wrapper around a missing external proof repository. Mathlib and its transitive dependencies are external and pinned by `lake-manifest.json`.
