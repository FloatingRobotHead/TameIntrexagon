module

public import Walk

/-!
# Edge charts from incidence data

The tetrahedra incident to an edge are specified in linear or cyclic
order by recording their two other vertices. For a boundary edge the
first and last vertices give the two incident boundary triangles.
-/

@[expose] public section
namespace WeakSakuma.Frontier

open Set Topology Function unitInterval
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V} {i w : V} {b : Bool} {n : ℕ}

def incident (x : ↥K.points) (i w : V) : Prop := x.val i ≠ 0 ∧ x.val w ≠ 0

def inTriangle (x : ↥K.points) (i w u : V) : Prop :=
  ∀ z, z ≠ i → z ≠ w → x.val z ≠ 0 → z = u

structure Fan (K : Tower.Complex V) (i w : V) (b : Bool) (n : ℕ) where
  pos : 0 < n
  u : Fin n → V
  v : Fin n → V
  single : ∀ j, u j ≠ v j
  starts : Injective u
  ends : Injective v
  joins : ∀ j k, v j = u k ↔ j.val+1 = k.val ∨ b = true ∧ j.val+1 = n ∧ k.val = 0
  directed : ∀ j k, v j = u k → v k ≠ u j
  away : ∀ j, u j ≠ i ∧ u j ≠ w ∧ v j ≠ i ∧ v j ≠ w
  tetra : ∀ j, ∃ x : ↥K.points, incident x i w ∧ x.val (u j) ≠ 0 ∧ x.val (v j) ≠ 0
  cover : ∀ x : ↥K.points, incident x i w →
    ∃ j, ∀ z, z ≠ i → z ≠ w → x.val z ≠ 0 → z = u j ∨ z = v j

namespace Fan

variable [DecidableEq V] (F : Fan K i w b n)

theorem simplex (j : Fin n) (t : I) : seg (F.u j) (F.v j) t ∈ normalized K i w := by
  let p := seg (F.u j) (F.v j) t
  obtain ⟨ui,uw,vi,vw⟩ := F.away j
  have pi : p i = 0 := by simp [p,seg,ui,vi]
  have pw : p w = 0 := by simp [p,seg,uw,vw]
  have ps : ∑ z, p z = 1 := by simp [p,seg,Finset.sum_add_distrib]
  have pn (z) : 0 ≤ p z := by
    have a := t.property.1
    have c := t.property.2
    unfold p seg
    split <;> split <;> linarith
  let y : V → ℝ := fun z => ((if i = z then 1 else 0) + (if w = z then 1 else 0) + p z)/3
  obtain ⟨x,⟨xi,xw⟩,xu,xv⟩ := F.tetra j
  have hy : y ∈ K.points := by
    apply K.face _ x.property
    · intro z
      unfold y
      split <;> split <;> linarith [pn z]
    · simp [y,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,ps]
      norm_num
    · intro z hz
      have h (v) (hv : x.val v ≠ 0) : v ≠ z := fun e => hv (e.symm ▸ hz)
      simp [y,p,seg,h i xi,h w xw,h _ xu,h _ xv]
  refine ⟨⟨pi,pw,pn,⟨y,hy⟩,?_⟩,ps⟩
  intro z
  change y z = 0 ↔ z ≠ i ∧ z ≠ w ∧ p z = 0
  unfold y
  grind

theorem realized (p : V → ℝ) : p ∈ normalized K i w ↔ ∃ j t, seg (F.u j) (F.v j) t = p := by
  refine ⟨?_,?_⟩
  · rintro ⟨⟨pi,pw,pn,x,hx⟩,ps⟩
    obtain ⟨j,hj⟩ := F.cover x ⟨fun e => ((hx i).mp e).1 rfl,fun e => ((hx w).mp e).2.1 rfl⟩
    have he : p = fun z =>
        (if F.u j = z then p (F.u j) else 0) + if F.v j = z then p (F.v j) else 0 := by
      ext z
      by_cases e : F.u j = z
      · subst z; simp [(F.single j).symm]
      by_cases f : F.v j = z
      · subst z; simp [F.single j]
      simp only [if_neg e,if_neg f,add_zero]
      by_contra h
      have a : z ≠ i := fun u => h (u.symm ▸ pi)
      have c : z ≠ w := fun u => h (u.symm ▸ pw)
      have d : x.val z ≠ 0 := fun u => h ((hx z).mp u).2.2
      exact (hj z a c d).elim (Ne.symm e) (Ne.symm f)
    have eq : p (F.u j) + p (F.v j) = 1 := by
      rw [he] at ps
      simpa [Finset.sum_add_distrib] using ps
    refine ⟨j,⟨p (F.v j),pn _,by linarith [pn (F.u j)]⟩,?_⟩
    unfold seg
    simpa only [show 1 - p (F.v j) = p (F.u j) by linarith] using he.symm
  rintro ⟨j,t,rfl⟩
  exact F.simplex j t

def walk : Walk (normalized K i w) b n where
  pos := F.pos
  u := F.u
  v := F.v
  single := F.single
  starts := F.starts
  ends := F.ends
  directed := F.directed
  joins := F.joins
  realize := F.realized

end Fan

variable {D : Set ↥K.points}

/-- A linear list of incident tetrahedra has the two end triangles
in the boundary, with no other boundary faces containing the edge. -/
def EndTriangles (F : Fan K i w false n) (D : Set ↥K.points) : Prop :=
  ∀ x : ↥K.points, incident x i w → (x ∈ D ↔
    (∃ j, j.val = 0 ∧ inTriangle x i w (F.u j)) ∨
    (∃ j, j.val + 1 = n ∧ inTriangle x i w (F.v j)))

theorem endpoints [DecidableEq V] (F : Fan K i w false n) (H : EndTriangles F D)
    (j : Fin n) (t : I) :
    (⟨(F.walk.point (j,t)).val,(F.walk.point (j,t)).property.1⟩ : ↥(cone K i w)) ∈
      coneBoundary D i w ↔ (j.val = 0 ∧ t = 0) ∨ (j.val+1 = n ∧ t = 1) := by
  let p := seg (F.u j) (F.v j) t
  obtain ⟨ui,uw,vi,vw⟩ := F.away j
  have inc (x : ↥K.points) (hx : showsFace i w p x.val) : incident x i w :=
    ⟨fun e => ((hx i).mp e).1 rfl,fun e => ((hx w).mp e).2.1 rfl⟩
  constructor
  · rintro ⟨x,hx,hp⟩
    change showsFace i w p x.val at hp
    have a (h : x.val (F.u j) = 0) : t = 1 := by
      have e := ((hp _).mp h).2.2
      simp [p,seg,(F.single j).symm] at e
      exact Subtype.ext (show t.val = 1 by linarith)
    have c (h : x.val (F.v j) = 0) : t = 0 := by
      simpa [p,seg,F.single j] using ((hp _).mp h).2.2
    rcases (H x (inc x hp)).mp hx with ⟨k,e,d⟩|⟨k,e,d⟩
    · have ht : t = 0 := by
        by_contra h
        have u := (F.joins j k).mp (d _ vi vw (mt c h))
        simp [e] at u
      have hj := F.starts (d _ ui uw (fun h => zero_ne_one (ht.symm.trans (a h))))
      exact Or.inl ⟨hj.symm ▸ e,ht⟩
    · have ht : t = 1 := by
        by_contra h
        have u := (F.joins k j).mp (d _ ui uw (mt a h)).symm
        simp [e] at u
        omega
      have hj := F.ends (d _ vi vw (fun h => one_ne_zero (ht.symm.trans (c h))))
      exact Or.inr ⟨hj.symm ▸ e,ht⟩
  obtain ⟨x,hx⟩ := (F.simplex j t).1.2.2.2
  intro e
  refine ⟨x,(H x (inc x hx)).mpr ?_,hx⟩
  rcases e with ⟨e,rfl⟩ | ⟨e,rfl⟩
  · refine Or.inl ⟨j,e,?_⟩
    intro z zi zw hz
    by_contra h
    exact hz ((hx z).mpr ⟨zi,zw,by simp [seg,Ne.symm h]⟩)
  · refine Or.inr ⟨j,e,?_⟩
    intro z zi zw hz
    by_contra h
    exact hz ((hx z).mpr ⟨zi,zw,by simp [seg,Ne.symm h]⟩)

structure SimplicialLinks (K : Tower.Complex V) (D : Set ↥K.points) : Prop where
  closedFace : ∀ x y : ↥K.points, x ∈ D → (∀ z, x.val z = 0 → y.val z = 0) → y ∈ D
  fans : ∀ i w : V, i ≠ w → (∃ x : ↥K.points, incident x i w) →
    ((∀ x ∈ D, x.val i = 0 ∨ x.val w = 0) ∧ ∃ m, Nonempty (Fan K i w true m)) ∨
    (∃ m, ∃ F : Fan K i w false m, EndTriangles F D)

theorem SimplicialLinks.walks [DecidableEq V] (H : SimplicialLinks K D) : WalkLinks K D where
  closedFace := H.closedFace
  link i w ne h := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨x,hx⟩ := hp.2.2.2
    have inc : incident x i w := ⟨fun e => ((hx i).mp e).1 rfl,fun e => ((hx w).mp e).2.1 rfl⟩
    rcases H.fans i w ne ⟨x,inc⟩ with ⟨hd,m,⟨F⟩⟩|⟨m,F,hF⟩
    · exact Or.inl ⟨hd,m,⟨F.walk⟩⟩
    · exact Or.inr ⟨m,F.walk,endpoints F hF⟩

theorem SimplicialLinks.links (H : SimplicialLinks K D) : EdgeLinks K D := by
  classical
  exact H.walks.links

theorem SimplicialLinks.charts (H : SimplicialLinks K D) : EdgeCharts K D := H.links.charts

end
end WeakSakuma.Frontier
