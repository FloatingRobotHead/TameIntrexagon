# The tame intrexagon theorem and three corollaries

## Main theorem — inscribed trefoils in tame knots

> **Every nontrivial tame knot in Euclidean three-space contains six points, in cyclic order along the knot, whose consecutive straight chords form an embedded trefoil of either handedness.**

This is the principal theorem proved in this Lean development. The six vertices lie on the original knot, and the edges are straight segments joining them, including the closing edge. The theorem applies to continuous tame embeddings; no differentiability or analyticity assumption is imposed.

**Main Lean theorem:** [`PalomarTame.tame_intrexagon_complete`](Solution.lean#L162). Its proof applies the underlying theorem in [FinishPlane.lean](FinishPlane.lean). [MATHEMATICS.md](MATHEMATICS.md#the-main-theorem) gives the precise mathematical statement and definitions.

## Three corollaries of the main theorem

Each corollary concerns a nontrivial tame knot.

| Corollary | Conclusion proved |
|---|---|
| **Fáry–Milnor** | Total curvature is strictly greater than **4π**, with total curvature defined as the supremum over inscribed polygons. |
| **Second hull** | The second hull contains a **nondegenerate closed line segment**, using the plane-contact convention stated in the formalization. |
| **Milnor six-contact result** | Some plane meets **six cyclically separated arcs**, separated by off-plane samples; in particular, it contains six distinct points of the knot. |

These are the three consequences accompanying the main theorem. The eight declarations listed below give expanded statements and explicit consequences of these four results. The primary theorem is the one displayed above.

For the full scope of each corollary, see [MATHEMATICS.md](MATHEMATICS.md). The existing manuscript is included as [paper/Tame_Intrexagon.pdf](paper/Tame_Intrexagon.pdf), with its LaTeX source. That manuscript is carried over unchanged; this packaging work is not a new independent review of its argument.

## Read the statement before the proof

[Challenge.lean](Challenge.lean) is the standalone statement a reader should inspect. It defines a knot, tameness, ambient isotopy, the standard trefoil, and the six straight chords, then states the main theorem and corollaries. Its only imports are from the pinned Mathlib dependency. The eight `sorry` commands in that file are deliberate statement holes for Comparator, not part of the solution.

[Solution.lean](Solution.lean) repeats the statement definitions in the `PalomarTame` namespace and applies the existing theorems in the `Tame` namespace. The adapter preserves the curve and its continuity, periodicity, and embedding fields verbatim. Lean must verify each application; the adapter adds no mathematical hypothesis. It neither imports Challenge nor uses its proof holes.

The complete proof development is included in the root Lean modules and `Tame/`. It is not an external binary or an opaque proof service. Definitions and theorem names in that development retain their original names. Modules using the older source format have been converted to Lean's public module format; the conversion inventory is in [provenance/module-migration.json](provenance/module-migration.json).

## What Comparator compares

The configuration selects eight declarations, representing four result families:

| Family | Declarations in `PalomarTame` |
|---|---|
| Tame intrexagon | `tame_intrexagon_complete`, `tame_intrexagon_six` |
| Fáry–Milnor | `Curvature.fary_milnor` |
| Second hull | `ClassicalKnots.second_hull`, `second_hull_segment`, `second_hull_contacts` |
| Six contacts | `ClassicalKnots.milnor_six_intersections`, `six_distinct_coplanar_points` |

The allowed solution axioms are exactly `propext`, `Quot.sound`, and `Classical.choice`. There are no unspecified definition values in the Comparator configuration.

## Build

Install Lean through elan, Git, and Python 3.11 or newer. From this directory:

```sh
lake exe cache get
lake build
lake comparator
```

Use the committed `lean-toolchain` and `lake-manifest.json`. Do not run `lake update` to select newer dependencies. Lean is pinned to 4.36.0 and Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Initial dependency installation needs network access. Comparator's protected build needs a host that supports its sandbox.

For a bounded-parallelism compilation check of every included Lean module:

```sh
lake env python3 scripts/rebuild.py --jobs 4
python3 scripts/check_package.py
```

The extra compilation driver writes fresh objects and per-module logs under `.lake/palomar-check/`. It does not establish Comparator acceptance or independent-kernel acceptance. Run Comparator separately on a compatible host. See [VALIDATION.md](VALIDATION.md) for the checks actually completed on this package.

## Attribution and review

The project was developed with substantial AI assistance under Gabriel Aiden's direction. The available historical record does not identify every model or every contribution, so the metadata states those limits. No independent human referee report is claimed. The main theorem is presented as the project's result; its novelty has not been established by a comprehensive literature search. The three classical result families are not claimed as new theorems.

The package preserves the attribution to Tomás Correia in `Complement.lean`. See [NOTICE](NOTICE), [formalization.yaml](formalization.yaml), and [provenance/SOURCES.md](provenance/SOURCES.md) for source relationships and the inherited material.

## Submission status

This is a preparation package, not a Palomar registration. [SUBMISSION.md](SUBMISSION.md) lists the remaining publication steps. No GitHub upload, external submission, or registration is performed by extracting or building it.
