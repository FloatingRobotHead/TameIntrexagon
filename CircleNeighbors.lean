module
public import CircleSide

/-!
# The two neighbors of a vertex of a polygonal circle

Cut a small coordinate neighborhood into the two open arcs beside the
vertex. Each arc uses a single other vertex. The arcs attain a common
value of the original vertex coordinate by the intermediate value
theorem, so injectivity forces their other vertices to be different.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section

private structure CircleBranch (s : T) (U A : Set T) : Prop where
  inside : A ⊆ U
  nonempty : A.Nonempty
  conn : IsPreconnected A
  off : s ∉ A
  approaches : s ∈ closure A

private theorem circle_split {s : T} {U : Set T} (near : U ∈ 𝓝 s) :
    ∃ A B : Set T, CircleBranch s U A ∧ CircleBranch s U B ∧ Disjoint A B ∧
      {t | t = s ∨ t ∈ A ∨ t ∈ B} ∈ 𝓝 s := by
  obtain ⟨c,hs⟩ := ExteriorBoundary.angle s
  have tgt := c.map_source hs
  have cont := c.symm.continuousAt tgt
  have d : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c s) :=
    inter_mem (c.open_target.mem_nhds tgt) (cont (by rwa [c.left_inv hs]))
  obtain ⟨a,b,⟨l,r⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp d
  have arc (u v : ℝ) (sub : Ioo u v ⊆ Ioo a b) (lt : u < v)
      (cl : c s ∈ Icc u v) (off : c s ∉ Ioo u v) :
      CircleBranch s U (c.symm '' Ioo u v) := by
    have into : Ioo u v ⊆ c.target := fun _ ht => (inc (sub ht)).1
    have ne : (Ioo u v).Nonempty := exists_between lt
    refine ⟨image_subset_iff.mpr (fun _ ht => (inc (sub ht)).2),ne.image _,
      isPreconnected_Ioo.image _ (c.continuousOn_symm.mono into),?_,?_⟩
    · rintro ⟨w,hw,eq⟩
      apply off
      rwa [← eq,c.right_inv (into hw)]
    have m : c s ∈ closure (Ioo u v) := by rwa [closure_Ioo lt.ne]
    exact (c.left_inv hs) ▸ cont.continuousWithinAt.mem_closure_image m
  have left : Ioo a (c s) ⊆ Ioo a b := Ioo_subset_Ioo_right r.le
  have right : Ioo (c s) b ⊆ Ioo a b := Ioo_subset_Ioo_left l.le
  refine ⟨_,_,arc _ _ left l ⟨l.le,le_rfl⟩ (fun h => lt_irrefl _ h.2),
    arc _ _ right r ⟨le_rfl,r.le⟩ (fun h => lt_irrefl _ h.1),?_,?_⟩
  · refine disjoint_image_image (fun u hu v hv eq => ?_)
    exact (hu.2.trans hv.1).ne (c.symm.injOn (inc (left hu)).1 (inc (right hv)).1 eq)
  have nb := c.symm.image_mem_nhds tgt (isOpen_Ioo.mem_nhds ⟨l,r⟩)
  rw [c.left_inv hs] at nb
  apply mem_of_superset nb
  rintro _ ⟨u,hu,rfl⟩
  rcases lt_trichotomy u (c s) with h|h|h
  · exact .inr (.inl ⟨u,⟨hu.1,h⟩,rfl⟩)
  · exact .inl (by rw [h,c.left_inv hs])
  exact .inr (.inr ⟨u,⟨h,hu.2⟩,rfl⟩)

private theorem CircleBranch.cross {s : T} {U A : Set T} (a : CircleBranch s U A)
    {f : T → ℝ} (c : Continuous f) {x : T} (hx : x ∈ A) {v : ℝ}
    (lo : f x ≤ v) (hi : v < f s) : ∃ y ∈ A, f y = v := by
  have conn : IsPreconnected (insert s A) := a.conn.subset_closure (subset_insert _ _)
    (insert_subset a.approaches subset_closure)
  obtain ⟨y,hy,e⟩ := conn.intermediate_value (mem_insert_of_mem s hx) (mem_insert s A)
    c.continuousOn ⟨lo,hi.le⟩
  exact ⟨y,(mem_insert_iff.mp hy).resolve_left (fun h => hi.ne (e.symm.trans (congrArg f h))),e⟩

theorem circle_neighbors {V : Type} [Fintype V] (u : T → V → ℝ)
    (cu : Continuous u) (inj : Injective u) (nn : ∀ s i, 0 ≤ u s i)
    (total : ∀ s, ∑ i, u s i = 1)
    (small : ∀ s, ({i | u s i ≠ 0} : Set V).ncard ≤ 2)
    (i : V) (s : T) (one : u s i = 1) :
    ∃ a b : V, a ≠ b ∧ ∀ j,
      (∀ W ∈ 𝓝 s, ∃ t ∈ W, j ≠ i ∧ 0 < u t i ∧ 0 < u t j) ↔ j = a ∨ j = b := by
  let U := {t | 0 < u t i}
  have c : Continuous fun t => u t i := (continuous_apply i).comp cu
  have near : U ∈ 𝓝 s := (isOpen_lt continuous_const c).mem_nhds (by
    change 0 < u s i
    rw [one]
    exact one_pos)
  obtain ⟨A,B,left,right,sep,nb⟩ := circle_split near
  obtain ⟨a,ai,pa⟩ := circle_side u cu inj nn total small i s one
    left.conn left.nonempty left.off (fun _ ht => left.inside ht)
  obtain ⟨b,bi,pb⟩ := circle_side u cu inj nn total small i s one
    right.conn right.nonempty right.off (fun _ ht => right.inside ht)
  have diff : a ≠ b := by
    rintro rfl
    obtain ⟨x,hx⟩ := left.nonempty
    obtain ⟨y,hy⟩ := right.nonempty
    have lx : u x i < 1 := sub_pos.mp
      ((pa _ hx).trans_eq (circle_coords u total small ai (left.inside hx) (pa _ hx)).1)
    have ly : u y i < 1 := sub_pos.mp
      ((pb _ hy).trans_eq (circle_coords u total small ai (right.inside hy) (pb _ hy)).1)
    have hi : max (u x i) (u y i) < u s i := by rw [one]; exact max_lt lx ly
    obtain ⟨p,hp,ep⟩ := left.cross c hx (le_max_left _ _) hi
    obtain ⟨q,hq,eq⟩ := right.cross c hy (le_max_right _ _) hi
    have pq : u p i = u q i := ep.trans eq.symm
    obtain ⟨ap,zp⟩ := circle_coords u total small ai (left.inside hp) (pa _ hp)
    obtain ⟨aq,zq⟩ := circle_coords u total small ai (right.inside hq) (pb _ hq)
    have same : p = q := by
      apply inj
      funext k
      by_cases ki : k = i
      · exact ki.symm ▸ pq
      by_cases ka : k = a
      · rw [ka,ap,aq,pq]
      rw [zp _ ki ka,zq _ ki ka]
    exact disjoint_left.mp sep hp (same.symm ▸ hq)
  refine ⟨a,b,diff,fun j => ?_⟩
  constructor
  · intro visits
    obtain ⟨t,ht,ji,pi,pj⟩ := visits _ nb
    rcases ht with eq|hl|hr
    · subst t
      have v := (circle_coords u total small ji pi pj).1
      rw [one,sub_self] at v
      exact (pj.ne' v).elim
    · exact Or.inl (by_contra fun ne =>
        pj.ne' ((circle_coords u total small ai pi (pa _ hl)).2 _ ji ne))
    exact Or.inr (by_contra fun ne =>
      pj.ne' ((circle_coords u total small bi pi (pb _ hr)).2 _ ji ne))
  rintro (rfl|rfl) W hw
  · obtain ⟨t,ht,h⟩ := mem_closure_iff_nhds.mp left.approaches W hw
    exact ⟨t,ht,ai,left.inside h,pa _ h⟩
  obtain ⟨t,ht,h⟩ := mem_closure_iff_nhds.mp right.approaches W hw
  exact ⟨t,ht,bi,right.inside h,pb _ h⟩

end
end WeakSakuma
end
