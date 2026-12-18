# Tame corollaries: Comparator report

16 December 2026 (America/Chicago). Lean 4.36.0; Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

**Combined Comparator result: PASS, exit 0.** The run covers all three corollaries and reconfirms the main tame theorem. Its duration was 283.55 seconds, including statement comparison, axiom checks and full default-kernel replay.

All three statements apply to **every nontrivial tame knot** in Euclidean three-space. They do not require analytic, C1 or other smooth parametrizations.

| Result | Exact conclusion checked |
|---|---|
| Fáry–Milnor | Total curvature is strictly greater than 4π. Curvature is the extended-real supremum of turning-angle sums of cyclically inscribed polygons; infinite curvature is allowed. |
| Second hull | The formal second hull is nonempty and contains a nondegenerate closed segment. Every plane through each point has the four-cut witness; an additional endpoint supplies two excursions and their plane contacts. |
| Six-intersection theorem | One affine plane has a contact in each of six disjoint cyclic parameter arcs, separated by samples off the plane. A separate endpoint gives six pairwise distinct spatial points in that plane. |

## Target declarations

- `Tame.Curvature.fary_milnor`
- `Tame.ClassicalKnots.second_hull`
- `Tame.ClassicalKnots.second_hull_segment`
- `Tame.ClassicalKnots.second_hull_contacts`
- `Tame.ClassicalKnots.milnor_six_intersections`
- `Tame.ClassicalKnots.six_distinct_coplanar_points`

The same run also checks `Tame.tame_intrexagon_complete` and `Tame.tame_intrexagon_six`.

## What was compared

Separate base and corollary challenge modules were compiled against the pinned Mathlib version. They contain the reviewed knot and geometric definitions and the exact eight target signatures. Its target proofs intentionally use `sorry`; there are no definition holes. The solution is the previously saved complete proof export, with no edits to knot definitions, hypotheses, conclusions or proof terms. Only `propext`, `Quot.sound` and `Classical.choice` are permitted axioms in the solution.

Comparator checks that the target statements and their dependent definitions agree with the challenge and that the solution uses only the permitted axioms. It then runs the default Lean kernel on the full solution export. The challenge was prepared from the source declarations after reviewing their meanings. It is not an independently authored mathematical formalization or an independent human review.

The negative control preserves every target signature but adds 1 to each polygon's turning-angle contribution inside the total-curvature definition. Comparator rejected it with exit 1, identifying `Tame.Curvature.totalCurvature` as the mismatching definition. The unchanged challenge received the verdict above.

## Definitions and classical interpretations

**Fáry–Milnor.** The supremum-of-inscribed-polygons definition follows the general notion used in Milnor's 1950 paper. The project does not separately formalize its equality with the smooth curvature integral. The checked inequality is strict, not merely ≥4π.

**Second hull.** The `Wave`/`FourCuts` definitions require alternating weak and strict side samples around the parameter circle. They allow a tangential contact to count twice. The contact endpoint spells this out through two open half-space excursions whose endpoints lie on the plane. This fits the glancing-contact convention in the second-hull paper. The Lean package does not prove a general equivalence between `FourCuts` and a separate component-count definition, nor does it assert that the second hull has nonempty interior.

**Six intersections.** The formal statement includes separators off the plane between the six contacts; it is stronger than merely listing six potentially coincident parameters. There is also an explicit injective map of six spatial points. Milnor's published formulation uses intersection components. The off-plane separators support that interpretation mathematically, but the saved Lean endpoint is expressed through ordered arcs and contacts, not a component-cardinality formula. Transversality is not asserted.

Primary references checked for this interpretation:

- J. W. Milnor, *On the Total Curvature of Knots*, Annals of Mathematics 52 (1950), 248–257, [DOI](https://doi.org/10.2307/1969467). Sections 1–2 define polygonal/general total curvature; Theorem 4.8 concerns six intersection components. [Accessible transcription](https://paperzz.com/doc/7254332/on-the-total-curvature-of-knots).
- J. Cantarella, G. Kuperberg, R. B. Kusner and J. M. Sullivan, *The Second Hull of a Knotted Curve*, [author manuscript](https://arxiv.org/html/math/0204106v2). Section I gives the intersection-count conventions; the main theorem asserts second-hull nonemptiness.

## Elaboration mismatch resolved

The first unchanged challenge was rejected at `Tame.Curvature.turning`. A diagnostic comparison found equal types, reducibility hints, safety flags and parameters. The only differences in the turning formula were references to an automatically generated proof of the finite-index arithmetic condition: the monolithic challenge reused `Tame.IsTame._proof_1`, while the original separately compiled curvature module used `Tame.Curvature.turning._proof_1`. Splitting the challenge into `Base.lean` and `Challenge.lean` restored the original module boundary. The mathematical formula and the supplied solution data were unchanged. The initial failures and diagnostic expression dumps are retained.

## Provenance and execution limit

The source release is `Intrexagon_Classical_Corollaries_Lean436_v2.zip`. The proof data comes from `Tame_Four_Theorems_28_Checker_Evidence.zip`, entry `audit/four-theorems.ndjson`. The unmodified input SHA-256 is `1492833edac48c6bb20458a65b17c0721ce46d8182336c57553866014c90d315`; that identity was checked before use. This session rebuilt the challenge, not the full proof project.

The historical kernel export omitted four built-ins that Comparator requires: `Nat.lor`, `Nat.xor`, `String.mk` and `String.mk._proof_1`. They were exported afresh from this toolchain's `Init` and appended with rebased indices. Every byte of the original proof export remains an identical prefix, and no existing declaration was replaced. The appended declarations are included in the comparison and replay.

**This is an export-only run with the sandbox disabled.** A direct sandbox startup test failed because creating a NETLINK_ROUTE socket was not permitted. The command therefore uses `--inadvisably-no-sandbox`; Comparator's warning is preserved in the raw log. This result checks the supplied proof data but is not a successful test of the protected build/sandbox workflow. No untrusted project build runs inside the export-only comparison. Kernel correctness, the toolchain and trusted imported definitions remain part of the trust assumptions.

The accompanying evidence archive contains challenge/control sources, configuration, logs, exact commands, hashes, reviewed source excerpts, the primitive supplement and preparation scripts. Large proof exports are not duplicated; their saved-file identities and hashes are recorded. No new claim about the earlier 28-entry checker suite is made.
