module

public import Move
public import Heights
public import TorusObstruction

@[expose] public section
namespace Tame.Direct
open Set
lemma exclusive {A B C D E : Space} (b : Basis4 B C D A) (d : Basis4 A B C D)
    (e : Basis4 B C D E) (h : Hit A B C D E) : ¬ Hit B C D E A := by
  obtain ⟨H,s,hb,hc,hd,ha⟩ := heights b 0 0 0 1
  have he : H E-s ≠ 0 := by
    intro z
    have sub : Submodule.span ℝ {C-B,D-B,E-B} ≤ LinearMap.ker H := by
      apply Submodule.span_le.mpr
      intro x hx
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl <;> simp only [SetLike.mem_coe,LinearMap.mem_ker,map_sub] <;> linarith
    rw [show Submodule.span ℝ {C-B,D-B,E-B} = ⊤ from e] at sub
    have y : H (A-B) = 0 := sub Submodule.mem_top
    rw [map_sub] at y; linarith
  obtain ⟨_,⟨t,⟨l,r⟩,rfl⟩,u⟩ := h
  have pos : 0 < t := by
    apply l.lt_of_ne
    intro m
    rw [← m,edge_zero] at u
    obtain ⟨G,q,x,y,z,w⟩ := heights d 0 0 0 1
    linarith [flat x y z u]
  obtain ⟨a,b',c,ap,_,_,n,eq⟩ := u
  have hh := edgeH H s D E t
  rw [eq,triH H s _ _ _ n,ha,hb,hc,hd] at hh
  have ep : 0 < H E-s := lt_of_le_of_ne (le_of_not_gt fun neg =>
    (show ¬ t*(H E-s)<0 by linarith) (mul_neg_of_pos_of_neg pos neg)) he.symm
  rintro ⟨_,⟨k,⟨kl,kr⟩,rfl⟩,m⟩
  have z := flat hb hc hd m
  rw [edgeH,ha] at z
  rcases kr.eq_or_lt with rfl|lt
  · linarith
  linarith [mul_pos (sub_pos.mpr lt) ep]

lemma quad {A B C D : Space} (b : Basis4 A B C D) (g : Basis4 A C D B) :
    Easy (L A B ∪ L B C ∪ (L C D ∪ L D A)) := by
  apply ear b _ ((compactL _ _).union (compactL _ _)) (fun _ e t => incident b t e)
  rw [← union_assoc]
  exact tri g

lemma pent {A B C D E : Space} (b : Basis4 A B C D) (e : Basis4 A B C E)
    (f : Basis4 A C D E) (g : Basis4 A D E C)
    (j : Basis4 B C D E) (k : Basis4 B C D A)
    (m : Basis4 B D E A) (n : Basis4 B E A D) :
    Easy (L A B ∪ L B C ∪ (L C D ∪ L D E ∪ L E A)) := by
  have step {P Q R S U : Space} (p : Basis4 P Q R S) (q : Basis4 P Q R U)
      (r : Basis4 P R S U) (u : Basis4 P S U R) (free : ¬ Hit P Q R S U) :
      Easy (L P Q ∪ L Q R ∪ (L R S ∪ L S U ∪ L U P)) := by
    apply ear p _ (((compactL _ _).union (compactL _ _)).union (compactL _ _))
    · rintro x ((h|h)|h) t
      · exact incident p t (.inl h)
      · exact (free ⟨x,h,t⟩).elim
      exact incident q t (.inr h)
    convert quad r u using 1
    ac_rfl
  by_cases hit : Hit A B C D E
  · convert step j k m n (exclusive k b j hit) using 1
    ac_rfl
  exact step b e f g hit

def Pierced (v : V6) := Hit (v 0) (v 1) (v 2) (v 3) (v 4) ∨ Hit (v 0) (v 1) (v 2) (v 4) (v 5)
lemma piercedGP {v : V6} (tr : TrefoilHexagon v) (g : GP v) : Pierced v := by
  by_contra fail
  obtain ⟨inj,m,K,_,_,_,k⟩ := tr
  apply obstruction m
  have h : Easy (range (polygonMap v)) := by
    have eq : range (polygonMap v) = L (v 0) (v 1) ∪ L (v 1) (v 2) ∪
        (L (v 2) (v 3) ∪ L (v 3) (v 4) ∪ L (v 4) (v 5) ∪ L (v 5) (v 0)) := by
      rw [polygon_trace]
      ext x
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨i,t⟩
        fin_cases i
        · exact .inl (.inl t)
        · exact .inl (.inr t)
        · exact .inr (.inl (.inl (.inl t)))
        · exact .inr (.inl (.inl (.inr t)))
        · exact .inr (.inl (.inr t))
        exact .inr (.inr t)
      rintro ((t|t)|(((t|t)|t)|t))
      · exact ⟨0,t⟩
      · exact ⟨1,t⟩
      · exact ⟨2,t⟩
      · exact ⟨3,t⟩
      · exact ⟨4,t⟩
      exact ⟨5,t⟩
    rw [eq]
    apply ear (g 0 1 2 3 (by decide)) _ ((((compactL _ _).union (compactL _ _)).union
      (compactL _ _)).union (compactL _ _))
    · rintro x (((a|a)|a)|a) t
      · exact incident (g 0 1 2 3 (by decide)) t (.inl a)
      · exact (fail (.inl ⟨x,a,t⟩)).elim
      · exact (fail (.inr ⟨x,a,t⟩)).elim
      exact incident (g 0 1 2 5 (by decide)) t (.inr a)
    convert pent (g 0 2 3 4 (by decide)) (g 0 2 3 5 (by decide)) (g 0 3 4 5 (by decide))
      (g 0 4 5 3 (by decide)) (g 2 3 4 5 (by decide)) (g 2 3 4 0 (by decide))
      (g 2 4 5 0 (by decide)) (g 2 5 0 4 (by decide)) using 1
    ac_rfl
  obtain ⟨G,hg⟩ := h
  refine ⟨(K 1).symm.trans G,?_⟩
  change (G ∘ (K 1).symm) '' _ = _
  change K 1 '' _ = _ at k
  rw [image_comp,← k,Homeomorph.image_symm,preimage_image_eq _ (K 1).injective,hg]
end Tame.Direct
