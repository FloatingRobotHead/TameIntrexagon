module

public import PlanePrune

@[expose] public section

/-!
# Contracting a finite planar tree of convex sets

Root the tree at a piece containing the prescribed point. At each step
an ambient homeomorphism takes a terminal piece into a neighborhood of
its attachment and moves the adjacent piece into itself. The support
misses all other pieces. The product fixes the prescribed point and is
a positive dilation in a neighborhood of it.
-/
namespace Tame
open Set Filter Topology
local notation "P" => (ℝ × ℝ)

namespace PlaneEngulf
variable {p : P} {L N B U V : Set P}

private def LocalScale (p : P) (G : P ≃ₜ P) :=
  ∃ t : ℝ, 0 < t ∧ ∀ᶠ x in 𝓝 p, G x = p + t • (x-p)

private theorem LocalScale.fix {G : P ≃ₜ P} (a : LocalScale p G) : G p = p := by
  obtain ⟨t,_,eq⟩ := a
  simpa using eq.self_of_nhds

private theorem LocalScale.trans {F G : P ≃ₜ P}
    (a : LocalScale p F) (b : LocalScale p G) : LocalScale p (F.trans G) := by
  have h : Tendsto F (𝓝 p) (𝓝 p) := (F.continuous.tendsto p).trans_eq (by rw [a.fix])
  obtain ⟨s,ps,e⟩ := a
  obtain ⟨t,pt,d⟩ := b
  refine ⟨t*s,mul_pos pt ps,?_⟩
  filter_upwards [e,h.eventually d] with x hx hy
  change G (F x) = _
  rw [hy,hx,add_sub_cancel_left,smul_smul]

private theorem insert_leaf (cl : IsCompact L) (vl : Convex ℝ L)
    (vn : Convex ℝ N) (cb : IsClosed B) (dis : Disjoint L B)
    (adj : (L ∩ N).Nonempty) (op : IsOpen U) (sub : L ⊆ U)
    (hp : p ∈ N ∪ B) (ov : IsOpen V) (inside : N ∪ B ⊆ V) :
    ∃ F : P ≃ₜ P, EqOn F id Uᶜ ∧ MapsTo F (L ∪ (N ∪ B)) V ∧ LocalScale p F := by
  have ow := op.sdiff cb
  have sw : L ⊆ U \ B := fun _ h => ⟨sub h,disjoint_left.mp dis h⟩
  have choose : ∃ F : P ≃ₜ P, EqOn F id (U \ B)ᶜ ∧ MapsTo F L V ∧
      MapsTo F N N ∧ LocalScale p F := by
    by_cases pl : p ∈ L
    · have pn := hp.resolve_right (disjoint_left.mp dis pl)
      obtain ⟨F,e,m,s,a⟩ := plane_contract_local cl vl pl ow sw ov (inside hp)
      exact ⟨F,e,m,fun x h => vn.segment_subset pn h (s x),a⟩
    obtain ⟨q,ql,qn⟩ := adj
    obtain ⟨r,pr,n⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (cl.isClosed.isOpen_compl.mem_nhds pl)
    have sl : L ⊆ (U \ B) \ Metric.closedBall p r :=
      fun _ h => ⟨sw h,fun z => n z h⟩
    obtain ⟨F,e,m,s⟩ := plane_contract cl vl ql (ow.sdiff Metric.isClosed_closedBall)
      sl ov (inside (Or.inl qn))
    refine ⟨F,fun _ h => e (fun k => h k.1),m,fun x h => vn.segment_subset qn h (s x),
      1,one_pos,?_⟩
    filter_upwards [Metric.closedBall_mem_nhds p pr] with x hx
    rw [one_smul,add_sub_cancel]
    exact e (fun h => h.2 hx)
  obtain ⟨F,e,m,k,a⟩ := choose
  refine ⟨F,fun _ h => e (fun z => h z.1),?_,a⟩
  rintro x (hl|hn|hb)
  · exact m hl
  · exact inside (Or.inl (k hn))
  have eq : F x = x := e (fun h => h.2 hb)
  exact eq.symm ▸ inside (Or.inr hb)

private theorem shrink {s : Finset (Set P)}
    (cp : ∀ i ∈ s, IsCompact i) (cv : ∀ i ∈ s, Convex ℝ i) (ne : ∀ i ∈ s, i.Nonempty)
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → Disjoint (i ∩ j) k)
    (ext : IsPathConnected (region s)ᶜ) (op : IsOpen U) (sub : region s ⊆ U)
    (ov : IsOpen V) (pv : p ∈ V) {r : Set P} (pr : p ∈ r)
    (t : Finset (Set P)) (ts : t ⊆ s) (ct : IsConnected (region t)) (rt : r ∈ t) :
    ∃ F : P ≃ₜ P, EqOn F id Uᶜ ∧ MapsTo F (region t) V ∧ LocalScale p F := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have su (i) (hi : i ∈ t) : i ⊆ U := fun _ h => sub (mem_iUnion₂.mpr ⟨i,ts hi,h⟩)
    by_cases other : (t.erase r).Nonempty
    · obtain ⟨L,hl,lr,N,hn,adj,con,_,dis⟩ := prune cp
        (fun i hi => (cv i hi).isConnected (ne i hi)) no3 ext ts ct rt other
      have et : t.erase L ⊆ t := Finset.erase_subset _ _
      have er : r ∈ t.erase L := Finset.mem_erase.mpr ⟨lr.symm,rt⟩
      obtain ⟨G,fg,mg,ag⟩ := ih _ (Finset.erase_ssubset hl) (et.trans ts) con er
      have hp : p ∈ region (t.erase L) := mem_iUnion₂.mpr ⟨r,er,pr⟩
      have inside : region (t.erase L) ⊆ G ⁻¹' V := mg
      rw [cover hn] at hp inside
      have cb : IsClosed (region ((t.erase L).erase N)) :=
        (((t.erase L).erase N).isCompact_biUnion (f := id)
          (fun i hi => cp i (ts (et (Finset.mem_of_mem_erase hi))))).isClosed
      obtain ⟨F,ff,mf,af⟩ := insert_leaf (cp L (ts hl)) (cv L (ts hl))
        (cv N (ts (et hn))) cb dis adj op (su L hl) hp (ov.preimage G.continuous) inside
      refine ⟨F.trans G,?_,?_,af.trans ag⟩
      · intro x hx
        exact (congrArg G (ff hx)).trans (fg hx)
      rw [cover hl,cover hn]
      exact mf
    have eq : region t = r := by
      rw [cover rt]
      apply union_eq_self_of_subset_right
      intro x hx
      obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp hx
      exact (other ⟨i,hi⟩).elim
    rw [eq]
    obtain ⟨F,f,m,_,a⟩ := plane_contract_local (cp r (ts rt)) (cv r (ts rt)) pr op
      (su r rt) ov pv
    exact ⟨F,f,m,a⟩

end PlaneEngulf

theorem plane_engulf {s : Finset (Set P)}
    (cp : ∀ i ∈ s, IsCompact i) (cv : ∀ i ∈ s, Convex ℝ i) (ne : ∀ i ∈ s, i.Nonempty)
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → Disjoint (i ∩ j) k)
    (conn : IsConnected (⋃ i ∈ s, i)) (ext : IsPathConnected (⋃ i ∈ s, i)ᶜ)
    {U V : Set P} {p : P} (op : IsOpen U) (sub : (⋃ i ∈ s, i) ⊆ U)
    (hp : p ∈ ⋃ i ∈ s, i) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ G : P ≃ₜ P, EqOn G id Uᶜ ∧ MapsTo G (⋃ i ∈ s, i) V ∧ G p = p ∧
      ∃ t : ℝ, 0 < t ∧ ∀ᶠ x in 𝓝 p, G x = p + t • (x-p) := by
  obtain ⟨r,hr,pr⟩ := mem_iUnion₂.mp hp
  obtain ⟨G,e,m,a⟩ := PlaneEngulf.shrink cp cv ne no3 ext op sub ov pv pr s
    (Finset.Subset.refl _) conn hr
  exact ⟨G,e,m,a.fix,a⟩

end Tame
