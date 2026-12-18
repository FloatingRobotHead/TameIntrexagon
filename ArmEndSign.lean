module

public import ArmEndBase

@[expose] public section

/-! A sign on the incoming side of a planar interval controls every
approach to it. An opposite departure exactly at the first contact
must lie on the exterior side of the interval. -/
namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P J : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}

namespace Incoming
variable {a y : ℝ} {rev : Bool}

theorem on_arm (h : Incoming K H d a rev) (sj : SectionInterval K P J)
    (hp : IsClosed P) (eq : P = {x | H x = d}) (ha : K.curve a ∈ J) : ArmEnd K H d J rev := by
  intro x q y order off hy
  obtain ⟨b,hb,by',arc⟩ := h.final_arc sj hp eq ha hy
  have flat (u) (hu : u ∈ uIcc b y) : H (K.curve u) = d := by
    have on := sj.on_plane (arc _ hu)
    rw [eq] at on
    exact on
  have outside : x ∉ uIcc b y := fun hx => off (arc _ hx)
  cases rev
  · simp only [Bool.false_eq_true,↓reduceIte] at order by'
    rw [uIcc_of_le by'] at outside
    have xb : x < b := lt_of_not_ge (fun e => outside ⟨e,(order.1.trans order.2.1).le⟩)
    have marker (u : ℝ) (hu : u < b) : ∃ m ∈ uIoo u y, d < H (K.curve m) := by
      obtain ⟨m,⟨mb,pos⟩,um⟩ := (hb.and_eventually (lt_mem_nhds hu)).exists
      rw [uIoo_of_lt (hu.trans_le by')]
      exact ⟨m,⟨um,lt_of_lt_of_le mb by'⟩,pos⟩
    refine ⟨marker x xb,fun neg => ?_⟩
    rcases lt_or_ge q b with qb|bq
    · exact Or.inl (marker q qb)
    have qy := order.2.1
    have far : ∃ᶠ m in 𝓝 q, m < b ∧ H (K.curve m) < d := by
      refine (neg.and_eventually (gt_mem_nhds qy)).mono fun m hm => ⟨?_,hm.1⟩
      exact lt_of_not_ge fun e => hm.1.ne (flat m (by rw [uIcc_of_le by']; exact ⟨e,hm.2.le⟩))
    have e : b = q := bq.eq_or_lt.elim id (fun l => by
      obtain ⟨m,⟨lt,_⟩,gt⟩ := (far.and_eventually (lt_mem_nhds l)).exists
      exact (lt.not_ge gt.le).elim)
    subst b
    refine Or.inr ⟨hb.mono fun _ hu => hu.2,far.mono fun m hm => ⟨?_,hm.2⟩⟩
    rw [uIoo_of_gt (hm.1.trans qy)]
    exact ⟨hm.1,qy⟩
  · simp only [↓reduceIte] at order by'
    rw [uIcc_of_ge by'] at outside
    have bx : b < x := lt_of_not_ge (fun e => outside ⟨(order.1.trans order.2.1).le,e⟩)
    have marker (u : ℝ) (hu : b < u) : ∃ m ∈ uIoo u y, d < H (K.curve m) := by
      obtain ⟨m,⟨bm,pos⟩,mu⟩ := (hb.and_eventually (gt_mem_nhds hu)).exists
      rw [uIoo_of_gt (by'.trans_lt hu)]
      exact ⟨m,⟨lt_of_le_of_lt by' bm,mu⟩,pos⟩
    refine ⟨marker x bx,fun neg => ?_⟩
    rcases lt_or_ge b q with bq|qb
    · exact Or.inl (marker q bq)
    have yq := order.1
    have far : ∃ᶠ m in 𝓝 q, b < m ∧ H (K.curve m) < d := by
      refine (neg.and_eventually (lt_mem_nhds yq)).mono fun m hm => ⟨?_,hm.1⟩
      exact lt_of_not_ge fun e => hm.1.ne (flat m (by rw [uIcc_of_ge by']; exact ⟨hm.2.le,e⟩))
    have e : q = b := qb.eq_or_lt.elim id (fun l => by
      obtain ⟨m,⟨gt,_⟩,lt⟩ := (far.and_eventually (gt_mem_nhds l)).exists
      exact (lt.not_ge gt.le).elim)
    subst b
    refine Or.inr ⟨hb.mono fun _ hu => hu.2,far.mono fun m hm => ⟨?_,hm.2⟩⟩
    rw [uIoo_of_lt (yq.trans hm.1)]
    exact ⟨yq,hm.1⟩

end Incoming
end Tame.Ray.Box
