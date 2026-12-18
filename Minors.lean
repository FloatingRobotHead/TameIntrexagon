module

public import Alternation

@[expose] public section
namespace Tame.Direct
open Set Triangle Model
lemma lastSign {v : V6} (tr : TrefoilHexagon v) {H : Form} {s : ℝ}
    (u : H (v 1)-s=0) (r : H (v 2)-s=0) (w : 0<H (v 3)-s) (z : H (v 4)-s=0)
    (hit : Hit (v 3) (v 4) (v 5) (v 1) (v 2)) : H (v 5)-s<0 := by
  by_contra! pos
  obtain ⟨_,⟨t,ht,rfl⟩,i,j,k,hi,hj,hk,n,eq⟩ := hit
  have h := edgeH H s (v 1) (v 2) t
  rw [eq,triH H s _ _ _ n,u,r,z] at h
  have e : i = 0 := by
    by_contra bad
    linarith [mul_nonneg hk pos,mul_pos (hi.lt_of_ne (Ne.symm bad)) w]
  apply disjointEdges tr 1 4 (by decide) ⟨t,ht,rfl⟩
  refine ⟨k,⟨hk,by linarith⟩,?_⟩
  change edge (v 4) (v 5) k = edge (v 1) (v 2) t
  rw [eq,e,zero_smul,zero_add,edge,show 1-k=j by linarith]

set_option maxHeartbeats 1500000 in
lemma minors {v : V6} (tr : TrefoilHexagon v) {a u w z b c x y : ℝ}
    (sp : Basis4 (v 0) (v 1) (v 3) (v 4))
    (nv : Normal (u,z,w,a)) (nd : Normal (c,x,y,b))
    (ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2)
    (ed : point (v 0) (v 1) (v 3) (v 4) (c,x,y,b) = v 5)
    (ha : 0<a) (_hw : 0<w) (hz : 0<z) :
    0<b ∧ 0<c ∧ 0<b*u-a*c ∧ 0<y*z-w*x ∧ 0<b*w-a*y := by
  have test (A U W Z : ℝ) :
      ∃ (H : Form) (s : ℝ), H (v 0)-s=A ∧ H (v 1)-s=U ∧ H (v 3)-s=W ∧ H (v 4)-s=Z ∧
        H (v 2)-s= -u*U+z*Z+w*W-a*A ∧ H (v 5)-s= -c*U+x*Z+y*W-b*A := by
    obtain ⟨H,s,h,k,l,m⟩ := heights sp A U W Z
    refine ⟨H,s,h,k,l,m,?_,?_⟩
    · rw [← ev,value_of_point H s nv,h,k,l,m]
    rw [← ed,value_of_point H s nd,h,k,l,m]
  have hb : 0<b := by
    obtain ⟨H,s,A,U,W,Z,V,D⟩ := test 1 0 0 0
    have ne : H ≠ 0 := by rintro rfl; simp at A U; linarith
    by_contra! bad
    exact noSplit (tr.rotate 1) ne U.le (show H (v 2)-s ≤ 0 by linarith) W.le Z.ge
      (show 0 ≤ H (v 5)-s by linarith) (show 0 ≤ H (v 0)-s by linarith)
  have hu : 0<b*u-a*c := by
    obtain ⟨H,s,A,U,W,Z,V,D⟩ := test (-u) a 0 0
    have ne : H ≠ 0 := by rintro rfl; simp at W U; linarith
    have h : H (v 2)-s=0 := by linarith
    have g : Alt (H (v 5)-s) (H (v 0)-s) (H (v 1)-s) := alt (tr.rotate 2) ne h W Z
    rcases g with q|q <;> linarith [q.1,q.2.2]
  have hc : 0<c := by
    obtain ⟨H,s,A,U,W,Z,V,D⟩ := test c (-b) 0 0
    have ne : H ≠ 0 := by rintro rfl; simp at W U; linarith
    have h : H (v 5)-s=0 := by linarith
    have g : Alt (H (v 0)-s) (H (v 1)-s) (H (v 2)-s) := alt (tr.rotate 3) ne W Z h
    rcases g with q|q <;> linarith [q.1,q.2.1]
  have hr : 0<y*z-w*x := by
    obtain ⟨H,s,A,U,W,Z,V,D⟩ := test 0 0 z (-w)
    have ne : H ≠ 0 := by rintro rfl; simp at A W; linarith
    have h : H (v 2)-s=0 := by linarith
    rcases alt tr ne A U h with q|q <;> linarith [q.1,q.2.2]
  refine ⟨hb,hc,hu,hr,?_⟩
  have hit : Hit (v 3) (v 4) (v 5) (v 0) (v 1) ∨ Hit (v 3) (v 4) (v 5) (v 1) (v 2) :=
    pierced (tr.rotate 3)
  rcases hit with h|h
  · obtain ⟨H,s,A,U,W,Z,V,D⟩ := test 1 1 0 0
    obtain ⟨_,⟨t,_,rfl⟩,i,j,k,_,_,hk,n,eq⟩ := h
    have f := edgeH H s (v 0) (v 1) t
    rw [eq,triH H s _ _ _ n,A,U,W,Z] at f
    linarith [mul_nonpos_of_nonneg_of_nonpos hk (show H (v 5)-s ≤ 0 by linarith)]
  obtain ⟨H,s,A,U,W,Z,V,D⟩ := test w 0 a 0
  have r := lastSign tr U (by linarith) (by linarith) Z h
  linarith
end Tame.Direct
