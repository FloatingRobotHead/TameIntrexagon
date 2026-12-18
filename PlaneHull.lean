module

public import SeparatorLift
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Filling a planar compactum inside one complementary domain

An open connected region contains a compact connected neighborhood of
each of its compact subsets. For a complementary domain of a continuum,
one may also fill in all holes except the one containing the continuum.
-/
namespace Tame.PlaneHull
open Set Topology Metric
local notation "P" => ℝ × ℝ
variable {U E K T : Set P} {a q : P}

theorem enlarge_interior (op : IsOpen U) (cu : IsPathConnected U)
    (cp : IsCompact E) (sub : E ⊆ U) :
    ∃ T, E ⊆ interior T ∧ T ⊆ U ∧ IsCompact T ∧ IsConnected T := by
  obtain ⟨a,ha⟩ := cu.nonempty
  have patch (x : E) : ∃ V : Set P, V ∈ 𝓝 x.val ∧ a ∈ V ∧
      V ⊆ U ∧ IsCompact V ∧ IsConnected V := by
    obtain ⟨r,p,b⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (sub x.property))
    obtain ⟨γ,hγ⟩ := cu.joinedIn a ha x.val (sub x.property)
    have mem : x.val ∈ closedBall x.val r := mem_closedBall_self p.le
    refine ⟨range γ ∪ closedBall x.val r,
      Filter.mem_of_superset (closedBall_mem_nhds _ p) subset_union_right,
      Or.inl ⟨0,γ.source⟩,union_subset (range_subset_iff.mpr hγ) b,
      (isCompact_range γ.continuous).union (isCompact_closedBall _ _),?_⟩
    exact (isConnected_range γ.continuous).union ⟨x.val,⟨1,γ.target⟩,mem⟩
      ((convex_closedBall _ _).isConnected ⟨x.val,mem⟩)
  choose V nh av uv kv cv using patch
  obtain ⟨s,hs⟩ := cp.elim_nhds_subcover_nhdsSet'
    (fun x hx => V ⟨x,hx⟩) (fun x hx => nh ⟨x,hx⟩)
  let W := ⋃ x ∈ s, V x
  have kw : IsCompact W := s.isCompact_biUnion fun x _ => kv x
  refine ⟨insert a W,?_,insert_subset ha (iUnion₂_subset fun x _ => uv x),
    kw.insert a,⟨a,mem_insert _ _⟩,isPreconnected_of_forall a ?_⟩
  · intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (mem_nhdsSet_iff_forall.mp hs _ hx) (subset_insert _ _)
  rintro y (rfl|hy)
  · exact ⟨{_},singleton_subset_iff.mpr (mem_insert _ _),rfl,rfl,isPreconnected_singleton⟩
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp hy
  exact ⟨V x,(subset_biUnion_of_mem hx).trans (subset_insert _ _),av x,h,(cv x).2⟩

theorem enlarge (op : IsOpen U) (cu : IsPathConnected U)
    (cp : IsCompact E) (sub : E ⊆ U) :
    ∃ T, E ⊆ T ∧ T ⊆ U ∧ IsCompact T ∧ IsConnected T := by
  obtain ⟨T,s,h⟩ := enlarge_interior op cu cp sub
  exact ⟨T,s.trans interior_subset,h⟩

def fill (T : Set P) (q : P) := (pathComponentIn Tᶜ q)ᶜ

theorem subset_fill (T : Set P) (q : P) : T ⊆ fill T q :=
  fun _ h p => pathComponentIn_subset p h

theorem fill_closed (cl : IsClosed T) (q : P) : IsClosed (fill T q) :=
  (cl.isOpen_compl.pathComponentIn q).isClosed_compl

theorem exterior_connected (hq : q ∉ T) : IsPathConnected (fill T q)ᶜ := by
  rw [fill,compl_compl]
  exact isPathConnected_pathComponentIn hq

theorem fill_connected (cl : IsClosed T) (ct : IsConnected T) (q : P) :
    IsConnected (fill T q) := by
  obtain ⟨x,hx⟩ := ct.nonempty
  have sub := subset_fill T q
  refine ⟨⟨x,sub hx⟩,isPreconnected_of_forall x ?_⟩
  intro y hy
  by_cases yT : y ∈ T
  · exact ⟨T,sub,hx,yT,ct.2⟩
  let V := pathComponentIn Tᶜ y
  have p : IsPathConnected V := isPathConnected_pathComponentIn yT
  have v : V ⊆ fill T q := fun _ h g =>
    hy (JoinedIn.trans g (JoinedIn.symm h))
  have ne : V ≠ univ := fun eq => pathComponentIn_subset
    (show x ∈ V from eq.symm ▸ mem_univ _) hx
  obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨p.nonempty,ne⟩
  have zT : z ∈ T := not_not.mp (frontier_reached cl.isOpen_compl y hz)
  exact ⟨T ∪ closure V,union_subset sub (closure_minimal v (fill_closed cl q)),
    Or.inl hx,Or.inr (subset_closure (mem_pathComponentIn_self yT)),
    ct.2.union z zT hz.1 p.isConnected.2.closure⟩

theorem fill_subset (cl : IsClosed T) (sub : T ⊆ U) (co : IsConnected Uᶜ)
    (hq : q ∉ U) : fill T q ⊆ U := by
  have ih : Uᶜ ⊆ Tᶜ := compl_subset_compl.mpr sub
  have reach : Uᶜ ⊆ connectedComponentIn Tᶜ q :=
    co.2.subset_connectedComponentIn hq ih
  have pc := cl.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (ih hq))
  have all : Uᶜ ⊆ pathComponentIn Tᶜ q := reach.trans
    (pc.subset_pathComponentIn (mem_connectedComponentIn (ih hq)) (connectedComponentIn_subset _ _))
  exact fun _ h => not_not.mp (fun n => h (all n))

theorem hull (cl : IsClosed K) (ck : IsConnected K) (hq : q ∈ K)
    (bounded : Bornology.IsBounded (pathComponentIn Kᶜ a))
    (cp : IsCompact T) (ct : IsConnected T) (sub : T ⊆ pathComponentIn Kᶜ a) :
    T ⊆ fill T q ∧ fill T q ⊆ pathComponentIn Kᶜ a ∧ IsCompact (fill T q) ∧
      IsConnected (fill T q) ∧ IsPathConnected (fill T q)ᶜ := by
  have out : q ∉ pathComponentIn Kᶜ a := subset_fill K a hq
  have s := fill_subset cp.isClosed sub (fill_connected cl ck a) out
  exact ⟨subset_fill T q,s,isCompact_iff_isClosed_bounded.mpr ⟨fill_closed cp.isClosed q,
    bounded.subset s⟩,fill_connected cp.isClosed ct q,exterior_connected (fun h => out (sub h))⟩

theorem compact_hull (cl : IsClosed K) (ck : IsConnected K) (ha : a ∉ K)
    (bounded : Bornology.IsBounded (pathComponentIn Kᶜ a))
    (cp : IsCompact E) (sub : E ⊆ pathComponentIn Kᶜ a) :
    ∃ F, E ⊆ interior F ∧ F ⊆ pathComponentIn Kᶜ a ∧ IsCompact F ∧
      IsConnected F ∧ IsPathConnected Fᶜ := by
  obtain ⟨T,h,s,t,c⟩ := enlarge_interior (cl.isOpen_compl.pathComponentIn a)
    (isPathConnected_pathComponentIn ha) cp sub
  obtain ⟨q,hq⟩ := ck.nonempty
  obtain ⟨b,r⟩ := hull cl ck hq bounded t c s
  exact ⟨fill T q,h.trans (interior_mono b),r⟩

end Tame.PlaneHull
