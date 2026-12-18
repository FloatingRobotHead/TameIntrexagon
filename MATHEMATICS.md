# The tame intrexagon theorem and three corollaries

The main claim is a statement about the geometry of every nontrivial tame knot, regardless of the regularity of its chosen parametrization. Six points can be chosen in their cyclic order along the knot so that joining consecutive points with straight segments produces a trefoil. The chords are drawn in the original Euclidean space, on the original embedding.

## The main theorem

Let $k:\mathbb R\to\mathbb R^3$ be continuous and period one, and injective on $[0,1)$. Its image is a knot. Call the knot **tame** if a homeomorphism of the whole ambient space takes its image onto an embedded finite polygon. Call it **trivial** if an ambient isotopy takes its image onto the standard round circle. Here an ambient isotopy starts at the identity, and both its forward maps and their inverses vary continuously with time and position together.

**Tame intrexagon theorem.** If the knot is tame and nontrivial, there are

$$
0\leq t_0<t_1<t_2<t_3<t_4<t_5<1
$$

such that the polygon with successive vertices $k(t_0),\ldots,k(t_5)$ is embedded and ambient isotopic to either handedness of the standard trefoil. The closing edge joins the last vertex to the first.

The standard trefoil is represented explicitly by

$$
u\longmapsto ((2+\cos 3u)\cos 2u,\ (2+\cos 3u)\sin 2u,\ \pm\sin 3u).
$$

The half-open edge parametrization in Lean assigns each shared vertex to exactly one outgoing edge. Its injectivity therefore expresses that nonadjacent edges do not meet and that the six-edge polygon is embedded; it does not incorrectly forbid the ordinary meeting of adjacent edges at their common vertex. The expanded endpoint also gives distinct vertices and identifies the union of the six closed straight segments.

The hypotheses impose no differentiability, finite-curvature, or analyticity assumption. The statement does not cover wild knots. It does not say that arbitrary six points form a trefoil or that the inscribed trefoil has the same knot type as its parent.

The original theorem declarations are in `FinishPlane.lean`, using the definitions in `Tame/Statement.lean`. The submission endpoints are `PalomarTame.tame_intrexagon_complete` and `PalomarTame.tame_intrexagon_six`.

## Strict Fáry–Milnor total curvature

For a cyclic polygon, take the sum of the exterior angles between consecutive directed edges. Define the total curvature of the original curve to be the supremum of these sums over all cyclically ordered inscribed polygons. The supremum takes values in the extended nonnegative reals and may be infinite.

**Corollary.** Every nontrivial tame knot has total curvature strictly greater than $4\pi$.

The formal proof first establishes the strict inequality for an embedded six-edge trefoil. The intrexagon theorem supplies such an inscribed polygon, and its turning sum is one term in the supremum. This is the general polygonal-supremum formulation. The project does not separately identify that definition with a smooth curvature integral.

The original declaration is `Tame.Curvature.fary_milnor` in `FaryMilnor.lean`. The submission declaration is `PalomarTame.Curvature.fary_milnor`.

## A segment in the second hull

The formalization spells out its plane-contact convention. For a plane $H(x)=s$, where $H$ is a nonzero linear functional, consider the signed heights $H(k(t))-s$. A `FourCuts` witness consists of four cyclically ordered samples alternating weak and strict inequalities, with either choice of sign. This allows a tangential contact to count twice. A point belongs to `secondHull` when every plane through it has such a witness.

**Corollary.** The resulting second hull contains a nondegenerate closed line segment; in particular it is nonempty.

An additional endpoint supplies the associated contact description: for every plane through any point on the segment, one of its sides has two nonempty open excursions of the curve, each bounded by points on the plane. Adjacent excursions may share an endpoint.

This package does not claim that the second hull has nonempty interior. It also does not contain a separate general equivalence between `FourCuts` and every possible formulation using intersection components or multiplicities. Readers should use the convention written in the statement rather than infer one from the theorem's name.

The original declarations are `Tame.ClassicalKnots.second_hull`, `second_hull_segment`, and `second_hull_contacts`, in `ClassicKnots.lean` and `SixPoints.lean`. The submission declarations use the same suffixes under `PalomarTame.ClassicalKnots`.

## Six separated plane contacts

**Corollary.** Some affine plane meets the knot in six cyclically separated open arcs, with an off-plane sample separating consecutive contact arcs. There are also six pairwise distinct spatial points of the knot lying in one affine plane.

The arc formulation records six ordered separator parameters in an interval shorter than one period, together with a plane contact between each consecutive pair, including the closing interval. The separator samples are not on the plane. The distinct-point endpoint states injectivity of the six spatial points explicitly.

The classical six-intersection theorem is often phrased in terms of connected components of a plane intersection. The submitted endpoint instead records separated arcs and contacts. No transversality assertion or separate component-cardinality theorem is included among the compared declarations.

The original declarations are `Tame.ClassicalKnots.milnor_six_intersections` and `six_distinct_coplanar_points`. The submission declarations use the same suffixes under `PalomarTame.ClassicalKnots`.

## Mathematical sources and originality

The included manuscript `paper/Tame_Intrexagon.pdf` is the project's existing account of the tame theorem. This package preserves it unchanged. It has not received an independent human review recorded in the available materials. A comprehensive search establishing novelty of the main theorem or its proof has not been completed, so novelty is not asserted here.

The classical comparisons are:

1. J. W. Milnor, *On the Total Curvature of Knots*, Annals of Mathematics, second series, 52 (1950), 248–257. [DOI: 10.2307/1969467](https://doi.org/10.2307/1969467). This is the reference for the general total-curvature formulation and the six-intersection theorem. The code derives its stated versions from the intrexagon development rather than importing Milnor's conclusions as axioms.
2. J. Cantarella, G. Kuperberg, R. B. Kusner, and J. M. Sullivan, *The Second Hull of a Knotted Curve*. [Author manuscript, arXiv:math/0204106](https://arxiv.org/abs/math/0204106). This is the reference for the second-hull result and the glancing-contact convention. The code exposes its own exact `FourCuts` formulation.

The inherited development includes additional results beyond these eight submission endpoints. Their presence in the source tree does not make them additional advertised Comparator targets.
