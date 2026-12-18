module

public import ArcTriangle
public import BandsToArcs

@[expose] public section

/-!
# The open-pairs case for arbitrary continuous knots

The two open arcs come from the open-pairs alternative. We impose no
regularity or planar-subarc condition on the knot.
-/
namespace Tame.Ray.Box
open Set Tame.Directions

theorem SurroundedPairs.trefoil {K : Knot} (h : SurroundedPairs K) :
    HasTrefoilHexagon K := by
  obtain ⟨S,m,n,b₁,b₂,c₁,c₂,U,V,asc,oU,u,oV,v,sub,line,plane,sc,sb,rect⟩ :=
    bands_to_arcs h
  obtain ⟨A,hA,gen⟩ := generic_A (K := K) oU u oV line plane
  obtain ⟨C,hC,G,H,gc,hc,ind,bp,bn⟩ :=
    central_brackets (K := K) (A := A) oV v sub S (fun t ht => (sc A hA t ht).1)
      gen (fun C hC => (rect A hA C hC).1)
  obtain ⟨_,sur,D,sd,eq,order⟩ := rect A hA C hC
  exact arc_triangle (asc := asc) (sc A hA) sb sd (sub hC) eq order sur gc hc ind bp bn

theorem OpenPairs.trefoil {K : Knot} (h : OpenPairs K) :
    HasTrefoilHexagon K :=
  h.surrounding.trefoil

theorem no_openPairs_continuous {K : Knot} (no : ¬ HasTrefoilHexagon K) :
    ¬ OpenPairs K := fun h => no h.trefoil

end Tame.Ray.Box
