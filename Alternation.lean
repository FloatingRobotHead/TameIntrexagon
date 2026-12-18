module

public import Limit

@[expose] public section
namespace Tame.Direct
open Set
def Alt (x y z : ℝ) := (0<x ∧ y<0 ∧ 0<z) ∨ (x<0 ∧ 0<y ∧ z<0)
lemma alt {v : V6} (tr : TrefoilHexagon v) {H : Form} {s : ℝ} (ne : H ≠ 0)
    (a : H (v 0)-s=0) (b : H (v 1)-s=0) (c : H (v 2)-s=0) :
    Alt (H (v 3)-s) (H (v 4)-s) (H (v 5)-s) := by
  have aux (G : Form) (q : ℝ) (nz : G ≠ 0)
      (u : G (v 0)-q=0) (w : G (v 1)-q=0) (x : G (v 2)-q=0) :
      (0 ≤ G (v 3)-q → G (v 4)-q < 0) ∧ (0 ≤ G (v 5)-q → G (v 4)-q < 0) := by
    constructor
    · intro d; by_contra! e
      rcases le_total 0 (G (v 5)-q) with f|f
      · exact noSplit tr nz u.le w.le x.le d e f
      exact noSplit (tr.rotate 5) nz f u.le w.le x.ge d e
    intro f; by_contra! e
    rcases le_total 0 (G (v 3)-q) with d|d
    · exact noSplit tr nz u.le w.le x.le d e f
    exact noSplit (tr.rotate 1) nz w.le x.le d e f u.ge
  have p := aux H s ne a b c
  have n := aux (-H) (-s) (neg_ne_zero.mpr ne) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  simp only [LinearMap.neg_apply] at n
  rcases le_total 0 (H (v 3)-s) with d|d
  · have e := p.1 d
    exact .inl ⟨lt_of_not_ge fun h => by linarith [n.1 (by linarith)],e,
      lt_of_not_ge fun h => by linarith [n.2 (by linarith)]⟩
  have e := n.1 (by linarith)
  exact .inr ⟨lt_of_not_ge fun h => by linarith [p.1 h],by linarith,
    lt_of_not_ge fun h => by linarith [p.2 h]⟩

lemma disjointEdges {v : V6} (tr : TrefoilHexagon v) (i j : Fin 6)
    (ne : i ≠ j ∧ i ≠ j+1 ∧ i+1 ≠ j ∧ i+1 ≠ j+1) {p : Space}
    (a : p ∈ L (v i) (v (i+1))) (b : p ∈ L (v j) (v (j+1))) : False := by
  have f (k : Fin 6) (e : p ∈ L (v k) (v (k+1))) :
      ∃ x, polygonMap v x = p ∧ (x.1=k ∨ x.1=k+1) := by
    obtain ⟨s,⟨l,r⟩,rfl⟩ := e
    rcases r.eq_or_lt with rfl|lt
    · rw [edge_one]; exact ⟨_,polygonMap_vertices _ _,.inr rfl⟩
    exact ⟨(k,⟨s,l,lt⟩),rfl,.inl rfl⟩
  obtain ⟨x,rfl,h⟩ := f i a
  obtain ⟨y,e,g⟩ := f j b
  have eq := tr.1 e
  subst y
  rcases h with u|u <;> rcases g with t|t
  · exact ne.1 (u.symm.trans t)
  · exact ne.2.1 (u.symm.trans t)
  · exact ne.2.2.1 (u.symm.trans t)
  exact ne.2.2.2 (u.symm.trans t)

lemma spanTest {A B C D : Space}
    (h : ∀ (H : Form) (s : ℝ), H ≠ 0 → H A-s=0 → H B-s=0 → H C-s=0 → H D-s=0 → False) :
    Basis4 A B C D := by
  unfold Basis4
  by_contra bad
  obtain ⟨H,ne,sub⟩ := (Submodule.span ℝ {B-A,C-A,D-A}).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr bad)
  have f (x : Space) (m : x-A ∈ ({B-A,C-A,D-A} : Set Space)) : H x-H A=0 := by
    rw [← map_sub]
    exact sub (Submodule.subset_span m)
  exact h H (H A) ne (sub_self _) (f _ (by simp)) (f _ (by simp)) (f _ (by simp))

lemma proper {v : V6} (tr : TrefoilHexagon v) {t a b c : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : a+b+c=1)
    (e : edge (v 3) (v 4) t = a • v 0 + b • v 1 + c • v 2) :
    0<a ∧ 0<c ∧ 0<t ∧ t<1 ∧ Basis4 (v 0) (v 1) (v 3) (v 4) := by
  have ap : 0<a := by
    apply ha.lt_of_ne
    rintro rfl
    apply disjointEdges tr 1 3 (by decide) _ ⟨t,ht,rfl⟩
    refine ⟨c,⟨hc,by linarith⟩,?_⟩
    rw [show (3:Fin 6)+1=4 by decide,e,zero_smul,zero_add,edge,show 1-c=b by linarith] <;> rfl
  have cp : 0<c := by
    apply hc.lt_of_ne
    rintro rfl
    apply disjointEdges tr 0 3 (by decide) _ ⟨t,ht,rfl⟩
    refine ⟨b,⟨hb,by linarith⟩,?_⟩
    rw [show (3:Fin 6)+1=4 by decide,e,zero_smul,add_zero,edge,show 1-b=a by linarith] <;> rfl
  have eq (H : Form) (s : ℝ) := (edgeH H s (v 3) (v 4) t).symm.trans
    ((congrArg (fun p => H p-s) e).trans (triH H s _ _ _ n))
  have sp : Basis4 (v 0) (v 1) (v 3) (v 4) := by
    apply spanTest
    intro H s ne A B D E
    have z := eq H s
    rw [A,B,D,E] at z
    have C := (mul_eq_zero.mp (show c*(H (v 2)-s)=0 by linarith)).resolve_left cp.ne'
    rcases alt tr ne A B C with g|g <;> linarith [g.1]
  have g : Basis4 (v 0) (v 1) (v 2) (v 3) := by
    apply spanTest
    intro H s ne A B C D
    rcases alt tr ne A B C with q|q <;> linarith [q.1]
  obtain ⟨H,s,A,B,C,D⟩ := heights g 0 0 0 1
  have ne : H ≠ 0 := by rintro rfl; simp at A D; linarith
  have z := eq H s
  rw [A,B,C,D] at z
  refine ⟨ap,cp,ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_,sp⟩
  · rintro rfl; linarith
  rintro rfl
  rcases alt tr ne A B C with q|q <;> linarith [q.2.1]
end Tame.Direct
