module

public import ArmEndInside

@[expose] public section

/-! Lift the last point of the first section and the first point of
the last section. Both endpoint signs occur arbitrarily close to these
points inside the intervening open gap. -/
namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P I J : Set Space} {x y : ℝ}

/-- The two equations refer to the same plane. Their normal directions
specify the signs to seek at the initial and final endpoints respectively. -/
def ArmBoundary (K : Knot) (I J : Set Space) {P : Set Space} (E F : PlaneEquation P)
    (x y : ℝ) : Prop :=
  ∃ a b : ℝ, ((x ≤ a ∧ a < b ∧ b ≤ y) ∨ (y ≤ b ∧ b < a ∧ a ≤ x)) ∧
    (∀ t ∈ uIcc x a, K.curve t ∈ I) ∧ (∀ t ∈ uIcc b y, K.curve t ∈ J) ∧
    (∀ t ∈ uIoo a b, K.curve t ∉ I ∧ K.curve t ∉ J) ∧
    (∃ᶠ t in 𝓝 a, t ∈ uIoo a b ∧ E.d < E.H (K.curve t)) ∧
    (∃ᶠ t in 𝓝 b, t ∈ uIoo a b ∧ F.d < F.H (K.curve t))

theorem arm_boundary_forward (hp : IsClosed P) (E F : PlaneEquation P)
    (si : SectionInterval K P I) (sj : SectionInterval K P J) (ne : I ≠ J)
    (hi : ¬ ArmEnd K (-E.H) (-E.d) I true)
    (hj : ¬ ArmEnd K (-F.H) (-F.d) J false)
    (hx : K.curve x ∈ I) (hy : K.curve y ∈ J) (xy : x < y) (yx : y < x + 1) :
    ArmBoundary K I J E F x y := by
  obtain ⟨a,⟨⟨xa,ay⟩,ha⟩,last⟩ :=
    (isCompact_Icc.inter_right ((si.isClosed hp).preimage K.continuous)).exists_isGreatest
      (show (Icc x y ∩ K.curve ⁻¹' I).Nonempty from ⟨x,⟨le_rfl,xy.le⟩,hx⟩)
  obtain ⟨b,⟨⟨xb,by'⟩,hb⟩,first⟩ :=
    (isCompact_Icc.inter_right ((sj.isClosed hp).preimage K.continuous)).exists_isLeast
      (show (Icc x y ∩ K.curve ⁻¹' J).Nonempty from ⟨y,⟨xy.le,le_rfl⟩,hy⟩)
  have ay' : a < y := ay.lt_of_ne (fun e => si.outside sj ne ha (e.symm ▸ hy))
  have xb' : x < b := xb.lt_of_ne (fun e => si.outside sj ne hx (e.symm ▸ hb))
  have offI : K.curve (y-1) ∉ I := by
    have eq : K.curve (y-1) = K.curve y := by simpa using (K.periodic (y-1)).symm
    rw [eq]
    exact sj.outside si ne.symm hy
  have offJ := si.outside sj ne hx
  have init := si.in_turn hp offI hx ha ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  have tail := sj.in_turn hp offJ hb hy ⟨xb',by'.trans_lt yx⟩ ⟨xy,yx⟩
  have ab : a < b := by
    by_contra! ge
    apply si.outside sj ne ha
    exact tail a (by rw [uIcc_of_le by']; exact ⟨ge,ay⟩)
  have gap (t) (ht : t ∈ Ioo a b) : K.curve t ∉ I ∧ K.curve t ∉ J := by
    have bound : t ∈ Icc x y := ⟨xa.trans ht.1.le,ht.2.le.trans by'⟩
    exact ⟨fun h => ht.1.not_ge (last (show t ∈ Icc x y ∩ K.curve ⁻¹' I from ⟨bound,h⟩)),
      fun h => ht.2.not_ge (first (show t ∈ Icc x y ∩ K.curve ⁻¹' J from ⟨bound,h⟩))⟩
  refine ⟨a,b,Or.inl ⟨xa,ab,by'⟩,init,tail,?_⟩
  rw [uIoo_of_lt ab]
  exact ⟨gap,si.last_marker hp E hi ha ab (fun t ht => (gap t ht).1),
    sj.first_marker hp F hj hb ab (fun t ht => (gap t ht).2)⟩

theorem arm_boundary (hp : IsClosed P) (E F : PlaneEquation P)
    (si : SectionInterval K P I) (sj : SectionInterval K P J) (ne : I ≠ J)
    (rev : Bool) (hi : ¬ ArmEnd K (-E.H) (-E.d) I (!rev))
    (hj : ¬ ArmEnd K (-F.H) (-F.d) J rev)
    (hx : K.curve x ∈ I) (hy : K.curve y ∈ J)
    (turn : if rev then y < x ∧ x < y+1 else x < y ∧ y < x+1) :
    ArmBoundary K I J E F x y := by
  cases rev
  · exact arm_boundary_forward hp E F si sj ne hi hj hx hy turn.1 turn.2
  obtain ⟨b,a,ord,tail,init,gap,pos,neg⟩ :=
    arm_boundary_forward hp F E sj si ne.symm hj hi hy hx turn.1 turn.2
  refine ⟨a,b,ord.symm,?_,?_,?_⟩
  · rwa [uIcc_comm]
  · rwa [uIcc_comm]
  rw [uIoo_comm]
  exact ⟨fun t h => (gap t h).symm,neg,pos⟩

end Tame.Ray.Box
