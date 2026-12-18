module

public import Removal
public import ArcRealize

@[expose] public section
namespace Tame.Direct
open Set Filter Topology
noncomputable section
lemma closedHit (i j k l m : Fin 6) :
    IsClosed {v : V6 | Hit (v i) (v j) (v k) (v l) (v m)} := by
  let S : Set (V6 × Time × Time × Time × Time) :=
    {q | q.2.2.1.val+q.2.2.2.1.val+q.2.2.2.2.val=1 ∧
      edge (q.1 l) (q.1 m) q.2.1 = q.2.2.1.val • q.1 i + q.2.2.2.1.val • q.1 j + q.2.2.2.2.val • q.1 k}
  have cl : IsClosed S := by
    change IsClosed ({q : V6 × Time × Time × Time × Time | q.2.2.1.val+q.2.2.2.1.val+q.2.2.2.2.val=1} ∩ {q | edge (q.1 l) (q.1 m) q.2.1 = q.2.2.1.val • q.1 i + q.2.2.2.1.val • q.1 j + q.2.2.2.2.val • q.1 k})
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    exact isClosed_eq (by unfold edge; fun_prop) (by fun_prop)
  have eq : {v : V6 | Hit (v i) (v j) (v k) (v l) (v m)} = Prod.fst '' S := by
    ext v
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,a,b,c,ha,hb,hc,n,e⟩
      exact ⟨(v,⟨t,ht⟩,⟨a,ha,by linarith⟩,⟨b,hb,by linarith⟩,⟨c,hc,by linarith⟩),⟨n,e⟩,rfl⟩
    rintro ⟨⟨u,t,a,b,c⟩,⟨n,e⟩,rfl⟩
    exact ⟨_,⟨_,t.property,rfl⟩,_,_,_,a.property.1,b.property.1,c.property.1,n,e⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ cl

theorem pierced {v : V6} (tr : TrefoilHexagon v) : Pierced v := by
  have cl : IsClosed {v | Pierced v} := (closedHit 0 1 2 3 4).union (closedHit 0 1 2 4 5)
  by_contra fail
  obtain ⟨w,⟨t,n⟩,g⟩ := denseGP (tr.stable.and (cl.isOpen_compl.eventually_mem fail))
  exact n (piercedGP t g)

lemma forbid {A B C D E : Space} {H : Form} {s : ℝ}
    (a : H A-s<0) (b : H B-s<0) (c : H C-s<0) (d : 0<H D-s) (e : 0<H E-s) :
    ¬ Hit A B C D E := by
  rintro ⟨_,⟨t,⟨l,r⟩,rfl⟩,x,y,z,hx,hy,hz,n,p⟩
  have f := edgeH H s D E t
  rw [p,triH H s _ _ _ n] at f
  have m := add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hx a.le)
    (mul_nonpos_of_nonneg_of_nonpos hy b.le)) (mul_nonpos_of_nonneg_of_nonpos hz c.le)
  rcases r.eq_or_lt with rfl|lt
  · linarith
  linarith [mul_pos (sub_pos.mpr lt) d,mul_nonneg l e.le]

lemma noSplit {v : V6} (tr : TrefoilHexagon v) {H : Form} {s : ℝ} (ne : H ≠ 0)
    (a : H (v 0)-s ≤ 0) (b : H (v 1)-s ≤ 0) (c : H (v 2)-s ≤ 0)
    (d : 0 ≤ H (v 3)-s) (e : 0 ≤ H (v 4)-s) (f : 0 ≤ H (v 5)-s) : False := by
  obtain ⟨n,hn⟩ : ∃ n, 0 < H n := by
    by_contra! bad
    apply ne
    apply LinearMap.ext; intro x
    have t := bad (-x)
    rw [map_neg] at t
    exact le_antisymm (bad x) (neg_nonpos.mp t)
  let w : ℝ → V6 := fun t i => v i + t • (if i.val < 3 then -n else n)
  have cw : Continuous w := by apply continuous_pi; intro i; unfold w; fun_prop
  have eq : w 0 = v := by funext i; simp [w]
  have lim : Tendsto w (𝓝[>] 0) (𝓝 v) := eq ▸ cw.continuousWithinAt (x:=0) (s:=Ioi 0)
  obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and (lim.eventually tr.stable)).exists
  have p := mul_pos (show 0<t from ht) hn
  rcases pierced h with u|u
  · apply forbid (H:=H) (s:=s) _ _ _ _ _ u <;>
      norm_num [w,map_smul] <;> linarith
  apply forbid (H:=H) (s:=s) _ _ _ _ _ u <;>
    norm_num [w,map_smul] <;> linarith
end
end Tame.Direct
