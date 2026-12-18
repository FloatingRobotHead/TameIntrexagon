module

public import PlaneLift
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# A cut at a chosen intersection

Suppose a compactum admits real lifts of all circle coordinates. If it
is covered by finitely many connected closed pieces and no three meet,
then each edge of the intersection graph is a bridge. Put a real-valued
function on one piece with value one at the chosen intersection and zero
at its other intersections. Modulo one it extends by zero. The lift is
constant on the other pieces and distinguishes the two sides.
-/
namespace Tame
open Set
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1:ℝ)
variable {ι : Type*} {s : Finset ι}

private theorem const_of_zero_phase {S : Set P} (c : IsPreconnected S)
    {f : P → ℝ} (cf : Continuous f) (z : ∀ x ∈ S, (f x : 𝕋) = 0)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp c
  exact (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp (cf.comp continuous_subtype_val)
    (fun a b => (z _ a.property).trans (z _ b.property).symm) ⟨x,hx⟩ ⟨y,hy⟩

theorem plane_bridge (A : ι → Set P)
    (cp : ∀ i ∈ s, IsCompact (A i)) (conn : ∀ i ∈ s, IsConnected (A i))
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      Disjoint (A i ∩ A j) (A k))
    (exterior : ∀ a ∉ ⋃ i ∈ s, A i, ∀ b ∉ ⋃ i ∈ s, A i, JoinedIn (⋃ i ∈ s, A i)ᶜ a b)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (edge : (A i ∩ A j).Nonempty) :
    ∃ D : Set ι, i ∈ D ∧ j ∉ D ∧
      ∀ k ∈ s, ∀ l ∈ s, k ∈ D → l ∉ D → (A k ∩ A l).Nonempty → k = i ∧ l = j := by
  classical
  let K := ⋃ k ∈ s, A k
  let U := ⋃ k ∈ s.erase i, A k
  let B := ⋃ k ∈ (s.erase i).erase j, A k
  have cK : IsCompact K := s.finite_toSet.isCompact_biUnion cp
  have cU : IsCompact U := (s.erase i).finite_toSet.isCompact_biUnion
    (fun k hk => cp k (Finset.mem_of_mem_erase hk))
  have cB : IsCompact B := ((s.erase i).erase j).finite_toSet.isCompact_biUnion
    (fun k hk => cp k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))
  have sub (k) (hk : k ∈ s) : A k ⊆ K := fun _ h => mem_iUnion₂.mpr ⟨k,hk,h⟩
  have inB {k} (hk : k ∈ s) (ki : k ≠ i) (kj : k ≠ j) : A k ⊆ B :=
    fun _ h => mem_iUnion₂.mpr ⟨k,Finset.mem_erase.mpr ⟨kj,Finset.mem_erase.mpr ⟨ki,hk⟩⟩,h⟩
  have dis : Disjoint (A i ∩ B) (A i ∩ A j) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hx.2
    obtain ⟨kj,ki⟩ := Finset.mem_erase.mp hk
    obtain ⟨kn,ks⟩ := Finset.mem_erase.mp ki
    exact disjoint_left.mp (no3 i hi j hj k ks ne kn.symm kj.symm) hy hxk
  have ci := (cp i hi).isClosed
  obtain ⟨g,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed (ci.inter cB.isClosed)
    (ci.inter (cp j hj).isClosed) dis
  let f (x : P) : 𝕋 := if x ∈ A i then (g x : 𝕋) else 0
  have fi (x) (hx : x ∈ A i) : f x = (g x : 𝕋) := if_pos hx
  have fu (x) (hx : x ∈ U) : f x = 0 := by
    by_cases h : x ∈ A i
    · rw [fi x h]
      obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hx
      obtain ⟨ki,ks⟩ := Finset.mem_erase.mp hk
      by_cases kj : k = j
      · subst k
        rw [show g x = 1 from h1 ⟨h,hxk⟩,AddCircle.coe_period]
      rw [show g x = 0 from h0 ⟨h,inB ks ki kj hxk⟩,AddCircle.coe_zero]
    exact if_neg h
  have cf : ContinuousOn f K := by
    have a : ContinuousOn f (A i) :=
      ((AddCircle.continuous_mk' (1:ℝ)).comp g.continuous).continuousOn.congr (fun _ h => fi _ h)
    have b : ContinuousOn f U := continuousOn_const.congr (fun _ h => fu _ h)
    apply (a.union_of_isClosed b ci cU.isClosed).mono
    intro x hx
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hx
    by_cases e : k = i
    · exact Or.inl (e ▸ hxk)
    exact Or.inr (mem_iUnion₂.mpr ⟨k,Finset.mem_erase.mpr ⟨e,hk⟩,hxk⟩)
  obtain ⟨v,hv⟩ := plane_lift_of_nonseparating cK exterior ⟨K.domRestrict f,cf.restrict⟩
  obtain ⟨h,he⟩ := v.exists_restrict_eq cK.isClosed
  have hf (x) (hx : x ∈ K) : (h x : 𝕋) = f x := by
    rw [show h x = v ⟨x,hx⟩ from DFunLike.congr_fun he ⟨x,hx⟩]
    exact hv ⟨x,hx⟩
  obtain ⟨p,hp,hq⟩ := edge
  let r := h p - g p
  have onI (x) (hx : x ∈ A i) : h x - g x = r := by
    refine const_of_zero_phase (conn i hi).2 (h.continuous.sub g.continuous) ?_ hx hp
    intro y hy
    change ((h y - g y : ℝ) : 𝕋) = 0
    rw [AddCircle.coe_sub,hf _ (sub i hi hy),fi _ hy,sub_self]
  have other {k} (hk : k ∈ s) (ki : k ≠ i) {x y : P} (hx : x ∈ A k) (hy : y ∈ A k) :
      h x = h y := by
    refine const_of_zero_phase (conn k hk).2 h.continuous ?_ hx hy
    exact fun z hz => (hf _ (sub k hk hz)).trans
      (fu _ (mem_iUnion₂.mpr ⟨k,Finset.mem_erase.mpr ⟨ki,hk⟩,hz⟩))
  let D := {k | k = i ∨ ∀ x ∈ A k, h x = r}
  refine ⟨D,Or.inl rfl,?_,?_⟩
  · intro dj
    have e : h p = h p - g p := (Or.resolve_left dj ne.symm) p hq
    rw [show g p = 1 from h1 ⟨hp,hq⟩] at e
    linarith
  rintro k hk l hl dk dl ⟨x,hx,hy⟩
  have li : l ≠ i := fun e => dl (Or.inl e)
  have away : h x ≠ r := fun e => dl (Or.inr (fun y hyl => (other hl li hyl hy).trans e))
  have ki : k = i := Or.resolve_right dk (fun a => away (a x hx))
  subst k
  refine ⟨rfl,?_⟩
  by_contra lj
  apply away
  simpa only [show g x = 0 from h0 ⟨hx,inB hl li lj hy⟩,sub_zero] using onI x hx

end Tame
