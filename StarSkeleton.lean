module
public import Statement

/-!
# The two-skeleton of a finite family of sets

The edges and triangles are indexed by unordered sets of two and three
labels with nonempty common intersection. The incidence relation between
these two lists is inclusion of the underlying sets of labels.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {X V : Type}

abbrev Overlap (U : V → Set X) (n : ℕ) :=
  {s : Finset V // s.card = n ∧ ∃ x, ∀ v ∈ s, x ∈ U v}

namespace Overlap
variable {U : V → Set X} {n m : ℕ} [DecidableEq V]

private theorem edge (E : Fin m ≃ Overlap U 2) {u v : V} (ne : u ≠ v)
    (meet : (U u ∩ U v).Nonempty) : ∃ a, (E a).val = {u,v} := by
  obtain ⟨x,hu,hv⟩ := meet
  have sub : ∀ w ∈ ({u,v} : Finset V), x ∈ U w := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact hu
    exact hv
  obtain ⟨a,ha⟩ := E.surjective ⟨{u,v},Finset.card_pair ne,x,sub⟩
  exact ⟨a,congrArg Subtype.val ha⟩

private theorem face (T : Fin n ≃ Overlap U 3) {u v w : V}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (meet : (U u ∩ U v ∩ U w).Nonempty) :
    ∃ t, (T t).val = {u,v,w} := by
  obtain ⟨x,⟨hu,hv⟩,hw⟩ := meet
  have sub : ∀ y ∈ ({u,v,w} : Finset V), x ∈ U y := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact hu
    · exact hv
    exact hw
  obtain ⟨t,ht⟩ := T.surjective ⟨{u,v,w},Finset.card_eq_three.mpr ⟨u,v,w,uv,uw,vw,rfl⟩,x,sub⟩
  exact ⟨t,congrArg Subtype.val ht⟩

private theorem sides (E : Fin m ≃ Overlap U 2) {u v w : V} {a b c : Fin m}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (ha : (E a).val = {u,v}) (hb : (E b).val = {v,w}) (hc : (E c).val = {w,u}) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ d, d = a ∨ d = b ∨ d = c ↔ (E d).val ⊆ ({u,v,w} : Finset V) := by
  have ab : a ≠ b := by
    rintro rfl
    have h : u ∈ (E a).val := by simp [ha]
    simp [hb,uv,uw] at h
  have ac : a ≠ c := by
    rintro rfl
    have h : v ∈ (E a).val := by simp [ha]
    simp [hc,uv.symm,vw] at h
  have bc : b ≠ c := by
    rintro rfl
    have h : v ∈ (E b).val := by simp [hb]
    simp [hc,uv.symm,vw] at h
  let p : Fin m ↪ Finset V := ⟨fun d => (E d).val,fun _ _ h => E.injective (Subtype.ext h)⟩
  have all : ({a,b,c} : Finset (Fin m)).map p = ({u,v,w} : Finset V).powersetCard 2 := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hz
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_,(E d).property.1⟩
      change (E d).val ⊆ _
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl <;> simp [ha,hb,hc,Finset.insert_subset_iff]
    rw [Finset.card_map,Finset.card_powersetCard,
      Finset.card_eq_three.mpr ⟨u,v,w,uv,uw,vw,rfl⟩,Finset.card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩]
    decide
  refine ⟨ab,ac,bc,fun d => ?_⟩
  have h : p d ∈ ({a,b,c} : Finset (Fin m)).map p ↔
      p d ∈ ({u,v,w} : Finset V).powersetCard 2 := by rw [all]
  rw [Finset.mem_map',Finset.mem_powersetCard] at h
  simpa [p,(E d).property.1] using h

private theorem ends {S : Skeleton} (e : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2)
    (el : ∀ a, (E a).val = {e (S.left a),e (S.right a)})
    (a : Fin S.e) (u v : Fin S.v) : S.Ends a u v ↔ (E a).val = {e u,e v} := by
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact el _
    exact (el _).trans (Finset.pair_comm _ _)
  intro h
  have distinct : S.left a ≠ S.right a := by
    intro d
    have count := (E a).property.1
    simp [el a,d] at count
  have l : e (S.left a) ∈ ({e u,e v} : Finset V) := by rw [← h,el]; simp
  have r : e (S.right a) ∈ ({e u,e v} : Finset V) := by rw [← h,el]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton,e.injective.eq_iff] at l r
  unfold Skeleton.Ends
  grind

private theorem assemble {S : Skeleton} (e : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2)
    (T : Fin S.f ≃ Overlap U 3) (ne : ∀ v, (U v).Nonempty)
    (el : ∀ a, (E a).val = {e (S.left a),e (S.right a)})
    (step : ∀ t, ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (T t).val = {u,v,w} ∧
      (E (S.i t)).val = {u,v} ∧ (E (S.j t)).val = {v,w} ∧ (E (S.k t)).val = {w,u}) :
    S.Nerve (U ∘ e) ∧ S.Triangles ∧ S.Distinct ∧
      (∀ a v, v ∈ (E a).val ↔ v = e (S.left a) ∨ v = e (S.right a)) ∧
      (∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val) := by
  have raw (t) : S.i t ≠ S.j t ∧ S.i t ≠ S.k t ∧ S.j t ≠ S.k t ∧
      ∀ a, a = S.i t ∨ a = S.j t ∨ a = S.k t ↔ (E a).val ⊆ (T t).val := by
    obtain ⟨u,v,w,uv,uw,vw,ht,ha,hb,hc⟩ := step t
    rw [ht]
    exact sides E uv uw vw ha hb hc
  have dis : S.Distinct := fun t => ⟨(raw t).1,(raw t).2.1,(raw t).2.2.1⟩
  have end_iff := ends e E el
  refine ⟨?_,?_,dis,fun a v => by simp [el],fun a t => ?_⟩
  · constructor
    · intro a eq
      have c := (E a).property.1
      simp [el,eq] at c
    · intro a b u v ha hb
      exact E.injective (Subtype.ext (((end_iff a u v).mp ha).trans ((end_iff b u v).mp hb).symm))
    · intro u v
      change (U (e u) ∩ U (e v)).Nonempty ↔ _
      constructor
      · intro meet
        by_cases h : u = v
        · exact Or.inl h
        obtain ⟨a,ha⟩ := edge E (e.injective.ne h) meet
        exact Or.inr ⟨a,(end_iff a u v).mpr ha⟩
      rintro (rfl|⟨a,ha⟩)
      · simpa using ne (e u)
      obtain ⟨x,hx⟩ := (E a).property.2
      rw [(end_iff a u v).mp ha] at hx
      exact ⟨x,hx _ (by simp),hx _ (by simp)⟩
    intro u v w uv vw uw meet
    obtain ⟨x,⟨hu,hv⟩,hw⟩ := meet
    have p := e.injective.ne uv
    have q := e.injective.ne uw
    have r := e.injective.ne vw
    obtain ⟨a,ha⟩ := edge E p ⟨x,hu,hv⟩
    obtain ⟨b,hb⟩ := edge E r ⟨x,hv,hw⟩
    obtain ⟨c,hc⟩ := edge E q.symm ⟨x,hw,hu⟩
    obtain ⟨t,ht⟩ := face T p q r ⟨x,⟨hu,hv⟩,hw⟩
    obtain ⟨ab,ac,bc,sub⟩ := sides E p q r ha hb hc
    refine ⟨a,b,c,t,(end_iff _ _ _).mpr ha,(end_iff _ _ _).mpr hb,
      ((end_iff _ _ _).mpr hc).symm,?_⟩
    obtain ⟨ij,ik,jk⟩ := dis t
    apply (List.perm_ext_iff_of_nodup (by simp [ab,ac,bc]) (by simp [ij,ik,jk])).mpr
    intro d
    have sub' := (raw t).2.2.2 d
    rw [ht] at sub'
    simpa using (sub d).trans sub'.symm
  · intro t
    obtain ⟨u,v,w,_,_,_,_,ha,hb,hc⟩ := step t
    refine ⟨e.symm u,e.symm v,e.symm w,?_,?_,?_⟩ <;> simp [end_iff,ha,hb,hc]
  simpa [Skeleton.sidesOf] using (raw t).2.2.2 a

end Overlap

/-- Enumerating the unordered overlaps gives the precise two-skeleton
of the nerve, including every incidence of an edge in a triangle. -/
theorem cover_skeleton [Fintype V] (U : V → Set X) (ne : ∀ v, (U v).Nonempty) :
    ∃ (S : Skeleton) (e : Fin S.v ≃ V), S.Nerve (U ∘ e) ∧ S.Triangles ∧ S.Distinct ∧
      ∃ (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3),
        (∀ a v, v ∈ (E a).val ↔ v = e (S.left a) ∨ v = e (S.right a)) ∧
        (∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val) := by
  classical
  let e := (Fintype.equivFin V).symm
  let E := (Finite.equivFin (Overlap U 2)).symm
  let T := (Finite.equivFin (Overlap U 3)).symm
  have ends (a) : ∃ u v : Fin (Fintype.card V), (E a).val = {e u,e v} := by
    obtain ⟨u,v,_,eq⟩ := Finset.card_eq_two.mp (E a).property.1
    exact ⟨e.symm u,e.symm v,by simp [eq]⟩
  choose left right el using ends
  have steps (t) : ∃ a b c, ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (T t).val = {u,v,w} ∧
      (E a).val = {u,v} ∧ (E b).val = {v,w} ∧ (E c).val = {w,u} := by
    obtain ⟨u,v,w,uv,uw,vw,h⟩ := Finset.card_eq_three.mp (T t).property.1
    obtain ⟨x,hx⟩ := (T t).property.2
    rw [h] at hx
    have hu := hx u (by simp)
    have hv := hx v (by simp)
    have hw := hx w (by simp)
    obtain ⟨a,ha⟩ := Overlap.edge E uv ⟨x,hu,hv⟩
    obtain ⟨b,hb⟩ := Overlap.edge E vw ⟨x,hv,hw⟩
    obtain ⟨c,hc⟩ := Overlap.edge E uw.symm ⟨x,hw,hu⟩
    exact ⟨a,b,c,u,v,w,uv,uw,vw,h,ha,hb,hc⟩
  choose i j k step using steps
  let S : Skeleton := ⟨_,_,_,left,right,i,j,k⟩
  obtain ⟨nerve,tri,dis,ends',sides⟩ := Overlap.assemble (S := S) e E T ne el step
  exact ⟨S,e,nerve,tri,dis,E,T,ends',sides⟩

end
end WeakSakuma.Terminal
end
