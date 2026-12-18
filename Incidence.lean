module
public import Winding

/-!
# Local combinatorics for a terminal level

This file derives the mod two matrix conditions from incidences of
ordinary simplices. It also counts link cells by counting flags.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function Module
noncomputable section

theorem connected_by_cuts {A : Type*} (R : A → A → Prop) (o : A)
    (cut : ∀ U : Set A, U.Nonempty → Uᶜ.Nonempty → ∃ i ∈ U, ∃ j ∉ U, R i j) :
    ∀ i, Relation.ReflTransGen R o i := by
  intro i
  by_contra h
  obtain ⟨x,hx,y,hy,e⟩ := cut {x | Relation.ReflTransGen R o x} ⟨o,.refl⟩ ⟨i,h⟩
  exact hy (Relation.ReflTransGen.tail hx e)

namespace Skeleton
variable {S : Skeleton}

def sidesOf (S : Skeleton) (t : Fin S.f) : Finset (Fin S.e) := {S.i t,S.j t,S.k t}

def Distinct (S : Skeleton) : Prop :=
  ∀ t, S.i t ≠ S.j t ∧ S.i t ≠ S.k t ∧ S.j t ≠ S.k t

theorem by_sides (h : S.Distinct) (x : Vec S.e) (t : Fin S.f) :
    S.d₁ x t = ∑ a ∈ S.sidesOf t, x a := by
  obtain ⟨a,b,c⟩ := h t
  change x (S.i t) + x (S.j t) + x (S.k t) = _
  simp [sidesOf,a,b,c,add_assoc]

theorem side_bit (h : S.Distinct) (a : Fin S.e) (t : Fin S.f) :
    S.d₁ (atom a) t = if a ∈ S.sidesOf t then 1 else 0 := by
  rw [by_sides h]
  simp [atom,Pi.basisFun_apply,Pi.single_apply]

/-- The edge links have two points. Face adjacency is expressed by
crossing every nontrivial partition, without matrix conditions. -/
structure ClosedMesh (S : Skeleton) : Prop where
  triangles : S.Triangles
  distinct : S.Distinct
  cover : ∀ w, ∃ a, w = S.left a ∨ w = S.right a
  populated : Nonempty (Fin S.f)
  pair : ∀ a : Fin S.e, ∃ f g : Fin S.f, f ≠ g ∧
    ∀ t, a ∈ S.sidesOf t ↔ t = f ∨ t = g
  cut : ∀ U : Set (Fin S.f), U.Nonempty → Uᶜ.Nonempty →
    ∃ i ∈ U, ∃ j ∉ U, ∃ a, a ∈ S.sidesOf i ∧ a ∈ S.sidesOf j

namespace ClosedMesh
variable (h : S.ClosedMesh)
include h

theorem column (a : Fin S.e) : ∃ f g, f ≠ g ∧
    (∀ t, a ∈ S.sidesOf t ↔ t = f ∨ t = g) ∧ S.d₁ (atom a) = atom f + atom g := by
  obtain ⟨f,g,ne,p⟩ := h.pair a
  refine ⟨f,g,ne,p,?_⟩
  funext t
  simp only [side_bit h.distinct,p]
  by_cases u : t = f
  · subst t; simp [atom,Pi.basisFun_apply,ne]
  by_cases v : t = g
  · subst t; simp [atom,Pi.basisFun_apply,ne.symm]
  simp [atom,Pi.basisFun_apply,u,v]


/-- Connectedness of the dual graph forces connectedness of the
one-skeleton when there are no isolated vertices. -/
theorem vertices : S.VertexJoined := by
  obtain ⟨root⟩ := h.populated
  refine ⟨S.left (S.i root),connected_by_cuts _ _ ?_⟩
  intro U u v
  by_contra bad
  have across (a : Fin S.e) {i j} (e : S.Ends a i j) : i ∈ U ↔ j ∈ U := by
    constructor
    · intro hi
      by_contra hj
      exact bad ⟨i,hi,j,hj,a,e⟩
    intro hj
    by_contra hi
    exact bad ⟨j,hj,i,hi,a,e.elim (fun p => .inr p) (fun p => .inl p)⟩
  have endpoint (a : Fin S.e) : S.left a ∈ U ↔ S.right a ∈ U :=
    across a (.inl ⟨rfl,rfl⟩)
  have left (a : Fin S.e) {i j} (e : S.Ends a i j) : S.left a ∈ U ↔ i ∈ U := by
    rcases e with ⟨p,_⟩|⟨_,p⟩
    · rw [p]
    exact (endpoint a).trans (by rw [p])
  let P : Set (Fin S.f) := {t | S.left (S.i t) ∈ U}
  have common (t) (a) (e : a ∈ S.sidesOf t) : t ∈ P ↔ S.left a ∈ U := by
    obtain ⟨i,j,k,p,q,r⟩ := h.triangles t
    simp only [sidesOf,Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · exact Iff.rfl
    · exact (left _ p).trans ((across _ p).trans (left _ q).symm)
    exact (left _ p).trans ((across _ r).symm.trans (left _ r).symm)
  have contain (w : Fin S.v) : ∃ t, t ∈ P ↔ w ∈ U := by
    obtain ⟨a,e⟩ := h.cover w
    obtain ⟨t,_,_,m⟩ := h.pair a
    refine ⟨t,(common _ _ ((m t).mpr (.inl rfl))).trans ?_⟩
    rcases e with rfl|rfl
    · rfl
    exact endpoint a
  obtain ⟨w,hw⟩ := u
  obtain ⟨z,hz⟩ := v
  obtain ⟨s,hs⟩ := contain w
  obtain ⟨t,ht⟩ := contain z
  obtain ⟨i,hi,j,hj,a,ai,aj⟩ := h.cut P ⟨s,hs.mpr hw⟩ ⟨t,fun e => hz (ht.mp e)⟩
  exact hj ((common j a aj).mpr ((common i a ai).mp hi))

theorem surface : S.Surface := by
  obtain ⟨r⟩ := h.populated
  refine ⟨h.triangles,h.vertices,r,connected_by_cuts _ r ?_⟩
  intro U u v
  obtain ⟨i,hi,j,hj,a,ai,aj⟩ := h.cut U u v
  obtain ⟨f,g,_,p,e⟩ := h.column a
  refine ⟨i,hi,j,hj,a,?_⟩
  rcases (p i).mp ai with rfl|rfl <;> rcases (p j).mp aj with ej|ej
  · exact (hj (ej.symm ▸ hi)).elim
  · rw [ej]; exact e
  · rw [ej,add_comm]; exact e
  exact (hj (ej.symm ▸ hi)).elim

theorem top_cycle :
    S.d₁.dualMap (∑ t : Fin S.f, readBit t) = 0 := by
  apply (Pi.basisFun Bit (Fin S.e)).ext
  intro a
  obtain ⟨f,g,_,_,e⟩ := h.column a
  change (∑ t : Fin S.f, readBit t) (S.d₁ (atom a)) = 0
  rw [e,map_add,LinearMap.sum_apply,LinearMap.sum_apply]
  change ∑ t, atom f t + ∑ t, atom g t = 0
  simp [atom,Pi.basisFun_apply,Pi.single_apply,ZModModule.add_self]

theorem sum_zero (x : Vec S.e) : ∑ t, S.d₁ x t = 0 := by
  have z : (∑ t : Fin S.f, readBit t) (S.d₁ x) = 0 := DFunLike.congr_fun h.top_cycle x
  rw [LinearMap.sum_apply] at z
  exact z

/-- Closed, connected, and exact in degree one imply characteristic
two. In particular the link Euler count need not be assumed. -/
theorem sphere_count (exactness : S.AllExact) : S.chi = 2 := by
  let z := ∑ t : Fin S.f, readBit t
  obtain ⟨r⟩ := h.populated
  have nz : z ≠ 0 := by
    intro e
    have v : z (atom r) = 1 := by
      unfold z
      rw [LinearMap.sum_apply]
      change ∑ t, atom r t = 1
      simp [atom,Pi.basisFun_apply,Pi.single_apply]
    rw [e] at v
    exact zero_ne_one v
  have pos : 0 < finrank Bit (LinearMap.ker S.d₁.dualMap) := by
    apply (Module.finrank_pos_iff_exists_ne_zero (R := Bit) (M := LinearMap.ker S.d₁.dualMap)).mpr
    exact ⟨⟨z,LinearMap.mem_ker.mpr h.top_cycle⟩,fun e => nz (congrArg Subtype.val e)⟩
  have dim := S.d₁.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq,finrank_pi,Fintype.card_fin] at dim
  have low := Submodule.finrank_mono (S.allExact_iff.mp exactness)
  obtain ⟨v,_⟩ := h.vertices
  have ker := S.vertex_lower v
  have edge := S.edgeRank
  have vert := S.vertexRank
  have upper := S.surface_bound h.surface
  unfold chi at upper ⊢
  omega

end ClosedMesh

/-- A forest obtained one edge at a time, each time using a fresh
endpoint. There is no requirement that the initial forest be spanning. -/
inductive Forest (S : Skeleton) : Set (Fin S.e) → Prop where
  | empty : Forest S ∅
  | add {T a u v} (prev : Forest S T) (edge : S.Ends a u v) (ne : u ≠ v)
      (free : ∀ b ∈ T, S.left b ≠ u ∧ S.right b ≠ u) : Forest S (insert a T)

/-- Once two edges of a triangle are known, include the third. -/
inductive Reached (S : Skeleton) (T : Set (Fin S.e)) : Fin S.e → Prop where
  | base {a} (start : a ∈ T) : Reached S T a
  | first {t} (j : Reached S T (S.j t)) (k : Reached S T (S.k t)) : Reached S T (S.i t)
  | second {t} (i : Reached S T (S.i t)) (k : Reached S T (S.k t)) : Reached S T (S.j t)
  | third {t} (i : Reached S T (S.i t)) (j : Reached S T (S.j t)) : Reached S T (S.k t)

def TreeFill (S : Skeleton) : Prop := ∃ T, S.Forest T ∧ ∀ a, S.Reached T a

theorem Forest.solve {T : Set (Fin S.e)} (tree : S.Forest T) (x : Vec S.e) :
    ∃ y : Vec S.v, ∀ a ∈ T, S.d₀ y a = x a := by
  induction tree with
  | empty => exact ⟨0,fun _ h => h.elim⟩
  | @add T a u v prev edge ne free ih =>
    obtain ⟨y,e⟩ := ih
    let z : Vec S.v := fun p => if p = u then x a + y v else y p
    refine ⟨z,?_⟩
    rintro b (rfl|h)
    · rw [S.onEnds edge]
      simp [z,ne.symm,add_assoc,ZModModule.add_self]
    change z (S.left b) + z (S.right b) = _
    obtain ⟨i,j⟩ := free b h
    simp only [z,if_neg i,if_neg j]
    exact e b h

theorem TreeFill.exactness (tri : S.Triangles) (fill : S.TreeFill) : S.AllExact := by
  obtain ⟨T,tree,all⟩ := fill
  intro x cocycle
  obtain ⟨y,solve⟩ := tree.solve x
  let z := x - S.d₀ y
  have cycle : S.d₁ z = 0 := by
    have h : S.d₁ (S.d₀ y) = 0 := LinearMap.mem_ker.mp (S.complex tri ⟨y,rfl⟩)
    rw [show z = x - S.d₀ y from rfl,map_sub,h,sub_zero]
    exact funext cocycle
  have sum (t) : z (S.i t) + z (S.j t) + z (S.k t) = 0 := congrFun cycle t
  refine ⟨y,fun a => ?_⟩
  have zero : z a = 0 := by
    induction all a with
    | @base b h => exact sub_eq_zero.mpr (solve b h).symm
    | @first t _ _ j k => simpa [j,k] using sum t
    | @second t _ _ i k => simpa [i,k] using sum t
    | @third t _ _ i j => simpa [i,j] using sum t
  exact (sub_eq_zero.mp zero).symm

end Skeleton

namespace Level
variable {N : Level}

/-- Six edges labeled by the pairs of four vertices. Each face is
recorded by its unordered set of three edges. -/
structure Tet (S : Skeleton) (row : Finset (Fin S.f)) where
  f : Fin 4 ↪ Fin S.f
  cells : row = Finset.univ.map f
  a : Fin S.e
  b : Fin S.e
  c : Fin S.e
  d : Fin S.e
  e : Fin S.e
  g : Fin S.e
  abc : S.sidesOf (f 0) = {a,b,c}
  ade : S.sidesOf (f 1) = {a,d,e}
  bdg : S.sidesOf (f 2) = {b,d,g}
  ceg : S.sidesOf (f 3) = {c,e,g}

theorem triangle_sum {S : Skeleton} (distinct : S.Distinct) (x : Vec S.e)
    {i : Fin S.f} {a b c : Fin S.e} (h : S.sidesOf i = {a,b,c}) :
    S.d₁ x i = x a + x b + x c := by
  obtain ⟨p,q,r⟩ := distinct i
  have num : (S.sidesOf i).card = 3 := by simp [Skeleton.sidesOf,p,q,r]
  rw [h] at num
  have bc : b ≠ c := by
    intro eq
    rw [eq] at num
    by_cases k : a = c <;> simp [k] at num
  have ab : a ≠ b := by intro e; rw [e] at num; simp [bc] at num
  have ac : a ≠ c := by intro e; rw [e] at num; simp [bc,bc.symm] at num
  rw [Skeleton.by_sides distinct,h]
  simp [ab,ac,bc,add_assoc]

theorem Tet.parity {S : Skeleton} {row : Finset (Fin S.f)} (t : Tet S row)
    (distinct : S.Distinct) (x : Vec S.e) : ∑ i ∈ row, S.d₁ x i = 0 := by
  rw [t.cells,Finset.sum_map,Fin.sum_univ_four,triangle_sum distinct x t.abc,
    triangle_sum distinct x t.ade,triangle_sum distinct x t.bdg,triangle_sum distinct x t.ceg]
  calc
    _ = (x t.a + x t.a) + (x t.b + x t.b) + (x t.c + x t.c) +
      (x t.d + x t.d) + (x t.e + x t.e) + (x t.g + x t.g) := by ac_rfl
    _ = 0 := by simp [ZModModule.add_self]

/-- A boundary row is the image of a closed triangular component. -/
structure Rim (N : Level) (b : Fin N.c) where
  mesh : (N.surface b).ClosedMesh
  faces : Fin (N.surface b).f ↪ Fin N.sk.f
  edges : Fin (N.surface b).e ↪ Fin N.sk.e
  cells : N.rows (.inr b) = Finset.univ.map faces
  sides : ∀ i, N.sk.sidesOf (faces i) = ((N.surface b).sidesOf i).map edges

theorem Rim.parity {b : Fin N.c} (r : Rim N b) (distinct : N.sk.Distinct)
    (x : Vec N.sk.e) : ∑ i ∈ N.rows (.inr b), N.sk.d₁ x i = 0 := by
  rw [r.cells,Finset.sum_map]
  refine Eq.trans ?_ (r.mesh.sum_zero (x ∘ r.edges))
  apply Finset.sum_congr rfl
  intro i _
  rw [Skeleton.by_sides distinct,r.sides,Finset.sum_map,Skeleton.by_sides r.mesh.distinct]
  rfl

/-- No parity, chain equations, matrix connectivity, or aggregate
incidence counts are assumed here. -/
structure Complex (N : Level) where
  distinct : N.sk.Distinct
  tet : ∀ i, Tet N.sk (N.rows (.inl i))
  rim : ∀ b, Rim N b
  inhabited : Nonempty (Fin N.t)
  pair : ∀ a : Fin N.sk.f, ∃ i : Fin N.t, ∃ j : N.Row, .inl i ≠ j ∧
    ∀ k, a ∈ N.rows k ↔ k = .inl i ∨ k = j
  cut : ∀ U : Set (Fin N.t), U.Nonempty → Uᶜ.Nonempty →
    ∃ i ∈ U, ∃ j ∉ U, ∃ a, a ∈ N.rows (.inl i) ∧ a ∈ N.rows (.inl j)

namespace Complex
variable (h : N.Complex)
include h

theorem faces : N.Faces := by
  constructor
  · intro i; rw [(h.tet i).cells]; simp
  · intro b; rw [(h.rim b).cells]; simp
  intro a
  obtain ⟨i,j,ne,p⟩ := h.pair a
  have vals (k : N.Row) : (if a ∈ N.rows k then (1:ℤ) else 0) =
      (if k = .inl i then 1 else 0) + (if k = j then 1 else 0) := by
    by_cases e : k = .inl i
    · subst k; simp [p,ne]
    simp [p,e]
  simp [vals,Finset.sum_add_distrib]

theorem column (a : Fin N.sk.f) :
    ∃ i : Fin N.t, ∃ j : N.Row, .inl i ≠ j ∧
      (∀ k, a ∈ N.rows k ↔ k = .inl i ∨ k = j) ∧
      N.d₂ (atom a) = atom (.inl i) + atom j := by
  obtain ⟨i,j,ne,p⟩ := h.pair a
  refine ⟨i,j,ne,p,?_⟩
  funext k
  rw [N.d₂_apply]
  by_cases e : k = .inl i
  · subst k; simp [atom,Pi.basisFun_apply,Pi.single_apply,p,ne]
  by_cases u : k = j
  · subst k; simp [atom,Pi.basisFun_apply,Pi.single_apply,p,ne.symm]
  simp [atom,Pi.basisFun_apply,Pi.single_apply,p,e,u]

theorem incidence : N.Incidence := by
  obtain ⟨o⟩ := h.inhabited
  constructor
  · exact ⟨N.sk.left (h.tet o).a⟩
  · rintro (i|b) a
    · exact (h.tet i).parity h.distinct _
    exact (h.rim b).parity h.distinct _
  · refine ⟨o,connected_by_cuts _ o ?_⟩
    intro U u v
    obtain ⟨i,hi,j,hj,a,ai,aj⟩ := h.cut U u v
    obtain ⟨k,l,_,p,e⟩ := h.column a
    refine ⟨i,hi,j,hj,a,?_⟩
    have ne : (Sum.inl i : N.Row) ≠ .inl j :=
      fun z => hj (Sum.inl.inj z ▸ hi)
    rcases (p _).mp ai with x|x <;> rcases (p _).mp aj with y|y
    · exact (ne (x.trans y.symm)).elim
    · rw [x,y]; exact e
    · rw [x,y,add_comm]; exact e
    exact (ne (x.trans y.symm)).elim
  intro b
  obtain ⟨t⟩ := (h.rim b).mesh.populated
  let a := (h.rim b).faces t
  have mem : a ∈ N.rows (.inr b) := by rw [(h.rim b).cells]; exact Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩
  obtain ⟨k,l,_,p,e⟩ := h.column a
  have w := ((p _).mp mem).resolve_left (by simp)
  exact ⟨k,a,by rw [w]; exact e⟩

end Complex

open Classical

/-- In a double we keep every simplex of the first copy and only
the nonboundary simplices from the second. -/
abbrev Double {A B : Type} (e : B ↪ A) := A ⊕ {x : A // x ∉ range e}

theorem double_card {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] (e : B ↪ A) :
    (Fintype.card (Double e) : ℤ) = 2 * (Fintype.card A : ℤ) - Fintype.card B := by
  have r : Fintype.card {x : A // x ∈ range e} = Fintype.card B := Fintype.card_range e
  have le := Fintype.card_le_of_injective _ e.injective
  have comp := Fintype.card_subtype_compl (fun x : A => x ∈ range e)
  rw [r] at comp
  unfold Double
  rw [Fintype.card_sum,comp]
  omega

theorem double_fin_card {n c : ℕ} {s : Fin c → ℕ}
    (e : (Σ b, Fin (s b)) ↪ Fin n) :
    (Fintype.card (Double e) : ℤ) = 2 * (n : ℤ) - ∑ i, (s i : ℤ) := by
  rw [double_card e,Fintype.card_sigma]
  simp

/-- Every triangle on the boundary has just one boundary label. -/
def Complex.boundaryFaces (h : N.Complex) :
    (Σ b, Fin (N.surface b).f) ↪ Fin N.sk.f where
  toFun := fun p => (h.rim p.1).faces p.2
  inj' := by
    rintro ⟨b,f⟩ ⟨c,g⟩ e
    change (h.rim b).faces f = (h.rim c).faces g at e
    have mem (b) (f) : (h.rim b).faces f ∈ N.rows (.inr b) := by
      rw [(h.rim b).cells]
      exact Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
    obtain ⟨i,j,_,p⟩ := h.pair ((h.rim b).faces f)
    have x := ((p _).mp (mem b f)).resolve_left (by simp)
    have y := ((p (.inr c)).mp (e.symm ▸ mem c g)).resolve_left (by simp)
    have z := Sum.inr.inj (x.trans y.symm)
    subst c
    rw [(h.rim b).faces.injective e]

/-- Boundary inclusions used when forming the double. Faces are
automatically disjoint by the paired facet condition. -/
structure DoubleMesh (N : Level) where
  base : N.Complex
  vertices : (Σ b, Fin (N.surface b).v) ↪ Fin N.sk.v
  disjoint : ∀ b c, b ≠ c → Disjoint (range (base.rim b).edges) (range (base.rim c).edges)

namespace DoubleMesh
variable (d : N.DoubleMesh)

def edges : (Σ b, Fin (N.surface b).e) ↪ Fin N.sk.e where
  toFun := fun p => (d.base.rim p.1).edges p.2
  inj' := by
    rintro ⟨b,f⟩ ⟨c,g⟩ e
    change (d.base.rim b).edges f = (d.base.rim c).edges g at e
    by_cases eq : b = c
    · subst c
      rw [(d.base.rim b).edges.injective e]
    exact (Set.disjoint_left.mp (d.disjoint b c eq) (mem_range_self f) ⟨g,e.symm⟩).elim

abbrev V := Double d.vertices
abbrev E := Double d.edges
abbrev F := Double d.base.boundaryFaces
abbrev Tets (N : Level) := Fin N.t × Bool

theorem vertices_card : (Fintype.card d.V : ℤ) = N.dv :=
  double_fin_card (s := fun b => (N.surface b).v) d.vertices

theorem edges_card : (Fintype.card d.E : ℤ) = N.de :=
  double_fin_card (s := fun b => (N.surface b).e) d.edges

theorem faces_card : (Fintype.card d.F : ℤ) = N.df :=
  double_fin_card (s := fun b => (N.surface b).f) d.base.boundaryFaces

theorem tets_card : (Fintype.card (Tets N) : ℤ) = N.dt := by
  simp [Tets,dt,mul_comm]

/-- A flag is an incident vertex and simplex. -/
abbrev AtVertex {A B : Type} {k : ℕ} (corners : B → Fin k ↪ A) (x : A) :=
  {s : B // x ∈ range (corners s)}

theorem flag_count {A B : Type} [Fintype A] [Fintype B] {k : ℕ}
    (corners : B → Fin k ↪ A) {n : A → ℕ}
    (ids : ∀ i, Fin (n i) ≃ AtVertex corners i) :
    ∑ i, (n i : ℤ) = (k : ℤ) * Fintype.card B := by
  calc
    _ = ∑ i : A, ∑ s : B, if i ∈ range (corners s) then (1:ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have q := Fintype.card_congr (ids i)
      rw [Fintype.card_fin] at q
      rw [q,Finset.sum_boole,Fintype.card_subtype]
    _ = _ := by
      rw [Finset.sum_comm]
      have h (s : B) : ∑ i : A, (if i ∈ range (corners s) then (1:ℤ) else 0) = k := by
        have eq : Fintype.card {x : A // x ∈ range (corners s)} = Fintype.card (Fin k) :=
          Fintype.card_range (corners s)
        rw [Fintype.card_subtype,Fintype.card_fin] at eq
        rw [Finset.sum_boole,eq]
      simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [mul_comm]

/-- The link vertices, edges, and faces correspond respectively to
incident edges, triangles, and tetrahedra in the double. -/
structure VertexLinks (d : N.DoubleMesh) where
  ends : d.E → Fin 2 ↪ d.V
  tri : d.F → Fin 3 ↪ d.V
  tet : Tets N → Fin 4 ↪ d.V
  link : d.V → Skeleton
  closed : ∀ i, (link i).ClosedMesh
  fill : ∀ i, (link i).TreeFill
  vertices : ∀ i, Fin (link i).v ≃ AtVertex ends i
  edges : ∀ i, Fin (link i).e ≃ AtVertex tri i
  faces : ∀ i, Fin (link i).f ≃ AtVertex tet i

theorem VertexLinks.links {d : N.DoubleMesh} (h : d.VertexLinks) : N.Links := by
  let e := (Fintype.equivFin d.V).symm
  refine ⟨_,fun i => (h.link (e i)).v,fun i => (h.link (e i)).e,fun i => (h.link (e i)).f,
    d.vertices_card,fun i => (h.closed _).sphere_count (Skeleton.TreeFill.exactness (h.closed _).triangles (h.fill _)),?_,?_,?_⟩
  · have v := flag_count h.ends h.vertices
    rw [d.edges_card] at v
    exact (e.sum_comp (fun x => ((h.link x).v : ℤ))).trans (by simpa using v)
  · have u := flag_count h.tri h.edges
    rw [d.faces_card] at u
    exact (e.sum_comp (fun x => ((h.link x).e : ℤ))).trans (by simpa using u)
  have f := flag_count h.tet h.faces
  rw [tets_card] at f
  exact (e.sum_comp (fun x => ((h.link x).f : ℤ))).trans (by simpa using f)

theorem VertexLinks.geometry {d : N.DoubleMesh} (h : d.VertexLinks) : N.Geometry :=
  ⟨d.base.incidence,d.base.faces,h.links,fun b => (d.base.rim b).mesh.surface⟩

end DoubleMesh
end Level
end
end WeakSakuma.Terminal
end
