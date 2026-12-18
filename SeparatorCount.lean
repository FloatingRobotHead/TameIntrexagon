module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-!
# Disjoint separators with at least three complementary domains

For two disjoint connected closed sets, take in each complement the component
containing the other set. These components cover the space, since their union
is both open and closed. Thus three points cannot be separated from each other
by both sets. A countable dense set then supplies distinct triples as labels.
-/
namespace Tame
open Set Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]

private theorem separator_in_component {A B : Set X} {b : X}
    (oa : IsOpen Aᶜ) (cb : IsConnected B) (ab : Disjoint A B) (hb : b ∈ B) :
    B ⊆ pathComponentIn Aᶜ b := by
  have sub : B ⊆ Aᶜ := fun _ h k => Set.disjoint_left.mp ab k h
  have op : IsOpen (connectedComponentIn Aᶜ b) := oa.connectedComponentIn
  have pc := op.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (sub hb))
  exact (cb.2.subset_connectedComponentIn hb sub).trans
    (pc.subset_pathComponentIn (mem_connectedComponentIn (sub hb)) (connectedComponentIn_subset _ _))

variable [PreconnectedSpace X]

private theorem separator_cover {A B : Set X}
    (oa : IsOpen Aᶜ) (ob : IsOpen Bᶜ) (ca : IsConnected A) (cb : IsConnected B)
    (ab : Disjoint A B) :
    ∃ a b : X, ∀ x : X, JoinedIn Aᶜ b x ∨ JoinedIn Bᶜ a x := by
  obtain ⟨a,ha⟩ := ca.1
  obtain ⟨b,hb⟩ := cb.1
  have sa := separator_in_component ob ca ab.symm ha
  have sb := separator_in_component oa cb ab hb
  let U := pathComponentIn Aᶜ b ∪ pathComponentIn Bᶜ a
  have closed : IsClosed U := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have mem : x ∈ Aᶜ ∩ Bᶜ :=
      ⟨fun h => hx (Or.inr (sa h)),fun h => hx (Or.inl (sb h))⟩
    apply Filter.mem_of_superset (pathComponentIn_mem_nhds ((oa.inter ob).mem_nhds mem))
    intro y (p : JoinedIn (Aᶜ ∩ Bᶜ) x y)
    rintro (q|q)
    · exact hx (Or.inl (JoinedIn.trans q (p.symm.mono inter_subset_left)))
    exact hx (Or.inr (JoinedIn.trans q (p.symm.mono inter_subset_right)))
  have clopen : IsClopen U := ⟨closed, (oa.pathComponentIn b).union (ob.pathComponentIn a)⟩
  have full := clopen.eq_univ ⟨a,Or.inr (sa ha)⟩
  exact ⟨a,b,fun x => show x ∈ U from full.symm ▸ mem_univ x⟩

private def apart (A : Set X) (x y z : X) :=
  ¬ JoinedIn Aᶜ x y ∧ ¬ JoinedIn Aᶜ x z ∧ ¬ JoinedIn Aᶜ y z

private theorem separator_unique {A B : Set X}
    (oa : IsOpen Aᶜ) (ob : IsOpen Bᶜ) (ca : IsConnected A) (cb : IsConnected B)
    (ab : Disjoint A B) {x y z : X} (p : apart A x y z) (q : apart B x y z) : False := by
  obtain ⟨a,b,h⟩ := separator_cover oa ob ca cb ab
  rcases h x with ax|bx
  · rcases h y with ay|by'
    · exact p.1 (ax.symm.trans ay)
    rcases h z with az|bz
    · exact p.2.1 (ax.symm.trans az)
    exact q.2.2 (by'.symm.trans bz)
  rcases h y with ay|by'
  · rcases h z with az|bz
    · exact p.2.2 (ay.symm.trans az)
    exact q.2.1 (bx.symm.trans bz)
  exact q.1 (bx.symm.trans by')

theorem separator_countable [T2Space X] [SeparableSpace X] {ι : Type*} {I : Set ι}
    (A : ι → Set X) (cp : ∀ i ∈ I, IsCompact (A i)) (conn : ∀ i ∈ I, IsConnected (A i))
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (sep : ∀ i ∈ I, ∃ x y z : X, x ∉ A i ∧ y ∉ A i ∧ z ∉ A i ∧
      ¬ JoinedIn (A i)ᶜ x y ∧ ¬ JoinedIn (A i)ᶜ x z ∧ ¬ JoinedIn (A i)ᶜ y z) :
    I.Countable := by
  obtain ⟨D,count,dense⟩ := exists_countable_dense X
  haveI : Countable D := countable_coe_iff.mpr count
  have op (i : I) : IsOpen (A i.val)ᶜ := (cp i i.property).isClosed.isOpen_compl
  have label (i : I) : ∃ p : D × D × D, apart (A i.val) p.1.val p.2.1.val p.2.2.val := by
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := sep i i.property
    have pick (t : X) (ht : t ∉ A i.val) : ∃ d : D, JoinedIn (A i.val)ᶜ t d.val := by
      obtain ⟨d,hd,hd'⟩ := dense.exists_mem_open ((op i).pathComponentIn t)
        ⟨t,mem_pathComponentIn_self ht⟩
      exact ⟨⟨d,hd⟩,hd'⟩
    obtain ⟨a,ha⟩ := pick x hx
    obtain ⟨b,hb⟩ := pick y hy
    obtain ⟨c,hc⟩ := pick z hz
    exact ⟨(a,b,c),fun h => xy ((ha.trans h).trans hb.symm),
      fun h => xz ((ha.trans h).trans hc.symm),fun h => yz ((hb.trans h).trans hc.symm)⟩
  choose f hf using label
  apply countable_coe_iff.mp
  apply Function.Injective.countable (f := f)
  intro i j e
  apply Subtype.ext
  by_contra ne
  have hi := hf i
  rw [e] at hi
  exact separator_unique (op i) (op j) (conn _ i.property) (conn _ j.property)
    (disj _ i.property _ j.property ne) hi (hf j)

end Tame
