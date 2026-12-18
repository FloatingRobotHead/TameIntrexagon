module
public import TerminalEuler
public import BoundarySharp
public import BoundaryFill
public import InducedVertex
public import MinimalPart
public import Piece
public import SakumaIII

/-!
# The boundary surface at the terminal level

Every cycle on this boundary bounds there. At every boundary edge
there are two faces. Minimizing on either side of the marked curve
therefore gives two disjoint connected collections of triangles.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal Module
open scoped Classical
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem mark_bd {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (x : H.B.X) :
    x ∈ H.interiorSetᶜ ↔ {i | x ∈ D.star i} ⊆ W := by
  have h := bd (D.e.symm x)
  rw [D.e.apply_symm_apply] at h
  rw [h]
  exact ⟨fun a i hi => a i ((D.in_star_iff x i).mp hi),
    fun a i hi => a ((D.in_star_iff x i).mpr hi)⟩

theorem coface_pair (cf : Continuous F) (ad : P.Adapted m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    (t : Overlap D.star 3) :
    {s : Overlap D.star 4 | t.val ⊆ s.val}.ncard =
      if (↑t.val : Set D.V) ⊆ W then 1 else 2 := by
  obtain ⟨x,eq⟩ := D.face_point t
  have card : {i | x ∈ D.star i}.ncard = 3 := by
    rw [eq, Set.ncard_coe_finset,t.property.1]
  obtain ⟨le,iff⟩ := D.triangle_sides cf ad x card
  rw [D.extra_count eq] at le iff
  have h := D.mark_bd bd x
  rw [eq,Set.mem_compl_iff] at h
  have pos : 0 < {s : Overlap D.star 4 | t.val ⊆ s.val}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (D.coface4 (D.pure cf ad charts) t)
  split
  · next hs =>
      have ne := mt iff.mp (h.mpr hs)
      omega
  · next hs => exact iff.mpr (by_contra fun n => hs (h.mp n))

variable {D}
namespace Numbering
variable (N : D.Numbering)

def full : Numbered D.star :=
  ⟨N.sk,N.v,N.edge,N.face,N.nerve,N.triangles,N.distinct,N.endpoints,N.sides⟩

structure SurfaceData (L : Finset (Fin N.sk.f)) : Prop where
  outside : ∀ t ∈ L, ∀ x : H.B.X, {i | x ∈ D.star i} ⊆ (↑(N.face t).val : Set D.V) →
    x ∈ H.interiorSetᶜ
  paired : ∀ i ∈ N.sk.usedEdges L, (L.filter fun t => i ∈ N.sk.sidesOf t).card = 2
  marked : N.rimEdges ⊆ N.sk.usedEdges L
  fills : ∀ C ⊆ N.sk.usedEdges L, (∀ z : Vec N.sk.v, ∑ i ∈ C, N.sk.d₀ z i = 0) →
    ∃ Y ⊆ L, ∀ x : Vec N.sk.e, ∑ t ∈ Y, N.sk.d₁ x t = ∑ i ∈ C, x i

theorem surface_data (cf : Continuous F) (ad : P.Adapted m)
    (v : H.Verified F m) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∃ L, N.SurfaceData L := by
  obtain ⟨W,bd⟩ := D.boundary
  obtain ⟨B⟩ := numbered (induced D.star W) (fun i => D.star_nonempty i.val)
  obtain ⟨cov,faces⟩ := overlap_full_cover _ B.sk B.v B.E B.T B.ends B.sides
    (fun i => D.star_nonempty i.val) (D.boundary_cofaces charts bd)
  have tet := D.vertex_cofaces (D.pure cf ad charts)
  haveI : Nonempty (Overlap D.star 4) := ⟨(tet (N.v N.joined.choose)).choose⟩
  have pair := D.coface_pair cf ad charts bd
  obtain ⟨ex,_,sharp,_⟩ := N.full.sharp B pair (D.tetra_connected cf ad charts)
    N.exactness ⟨N.joined.choose⟩ (D.link_exact cf charts) tet cov faces
  have two := B.sk.exact_pair B.dis faces (N.full.even B pair) sharp
  let e : Fin B.sk.e ↪ Fin N.sk.e := N.full.edges B
  let b : Fin B.sk.f ↪ Fin N.sk.f := N.full.faces B
  let L := Finset.univ.map b
  have sides (t) : N.sk.sidesOf (b t) = (B.sk.sidesOf t).map e :=
    index_sides_eq D.star W N.sk B.sk N.edge N.face B.E B.T N.sides B.sides t
  have mem (a) : a ∈ N.sk.usedEdges L ↔ a ∈ range e := by
    rw [Skeleton.usedEdges,Finset.mem_biUnion]
    constructor
    · rintro ⟨t,ht,ha⟩
      obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp ht
      rw [sides] at ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    obtain ⟨s,hs⟩ := faces i
    exact ⟨b s,Finset.mem_map.mpr ⟨s,Finset.mem_univ _,rfl⟩,
      by rw [sides]; exact Finset.mem_map.mpr ⟨i,hs,rfl⟩⟩
  refine ⟨L,?_,?_,?_,?_⟩
  · intro t ht x hx
    have r : t ∈ range b := by simpa [L,Set.mem_range] using ht
    exact (D.mark_bd bd x).mpr (hx.trans ((index_range D.star W N.face B.T t).mp r))
  · intro a ha
    obtain ⟨i,rfl⟩ := (mem a).mp ha
    have he : (L.filter fun t => e i ∈ N.sk.sidesOf t) =
        (Finset.univ.filter fun s => i ∈ B.sk.sidesOf s).map b := by
      rw [show L = Finset.univ.map b from rfl, Finset.filter_map]
      congr 1
      ext t
      simp [sides]
    rw [he,Finset.card_map,two]
  · intro a ha
    obtain ⟨_,⟨s,rfl⟩,hl,hr⟩ := (D.mem_curveEdges N.sk N.v a).mp ha
    have out : H.curve s ∈ H.interiorSetᶜ := by
      change ¬ H.disk (diskBoundary s) ∈ H.interiorSet
      rw [v.proper]
      simp
    have inc := (D.mark_bd bd _).mp out
    apply (mem a).mpr
    apply (index_range D.star W N.edge B.E a).mpr
    intro i hi
    rcases (N.endpoints a i).mp hi with rfl|rfl
    · exact inc hl
    · exact inc hr
  · intro C sub cyc
    obtain ⟨Y,inc,hit⟩ := boundary_fill N.sk B.sk e b ex
      (induced_vertex D.star W N.sk B.sk N.v B.v N.edge B.E N.endpoints B.ends)
      (N.full.restrict_chain B) C (fun a ha => (mem a).mp (sub ha)) cyc
    exact ⟨Y,fun t ht => by simpa [L,Set.mem_range] using inc t ht,hit⟩
end Numbering
end
end WeakSakuma.Presentation.Rise.Triangulation
end
