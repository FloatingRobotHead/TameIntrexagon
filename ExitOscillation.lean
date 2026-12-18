module

public import CanonicalSection

@[expose] public section

/-!
# Oscillation at a genuine endpoint of the entire section

The first and last lifts after cutting at an exterior point have
one-sided exterior gaps. Each available arm sign occurs arbitrarily
close to its corresponding endpoint, even if the section has infinitely
many other nearby contacts on the outside.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

def Oscillation (K : Knot) (P I : Set Space) (E : PlaneEquation P) : Prop :=
  ∃ a b, FullArc K P I E a b ∧
    ((∃ᶠ t in 𝓝 a, E.H (K.curve t) < E.d) ∨ (∃ᶠ t in 𝓝 b, E.H (K.curve t) < E.d))

private theorem exterior_left {a x : ℝ} {I : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : ArmEnd K H d I false) (ha : K.curve a ∈ I) (xa : x < a)
    (outside : ∀ s ∈ Ioo x a, K.curve s ∉ I) : ∃ᶠ s in 𝓝 a, d < H (K.curve s) := by
  intro no
  obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp no
  obtain ⟨s,low,sa⟩ := exists_between
    (max_lt (max_lt la xa) (show a-1 < a by linarith))
  obtain ⟨⟨ls,xs⟩,as'⟩ := (show (l < s ∧ x < s) ∧ a-1 < s by
    simpa only [max_lt_iff] using low)
  obtain ⟨q,sq,qa⟩ := exists_between sa
  obtain ⟨t,ht,pos⟩ := (h s q a ⟨sq,qa,by linarith⟩ (outside _ ⟨xs,sa⟩) ha).1
  rw [uIoo_of_lt sa] at ht
  exact sub (show t ∈ Ioo l r from ⟨ls.trans ht.1,ht.2.trans ar⟩) pos

private theorem exterior_right {b x : ℝ} {I : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : ArmEnd K H d I true) (hb : K.curve b ∈ I) (bx : b < x)
    (outside : ∀ s ∈ Ioo b x, K.curve s ∉ I) : ∃ᶠ s in 𝓝 b, d < H (K.curve s) := by
  intro no
  obtain ⟨l,r,⟨lb,br⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp no
  obtain ⟨s,bs,high⟩ := exists_between
    (lt_min (lt_min br bx) (show b < b+1 by linarith))
  obtain ⟨⟨sr,sx⟩,sb⟩ := (show (s < r ∧ s < x) ∧ s < b+1 by
    simpa only [lt_min_iff] using high)
  obtain ⟨q,bq,qs⟩ := exists_between bs
  obtain ⟨t,ht,pos⟩ := (h s q b ⟨bq,qs,sb⟩ (outside _ ⟨bs,sx⟩) hb).1
  rw [uIoo_of_gt bs] at ht
  exact sub (show t ∈ Ioo l r from ⟨lb.trans ht.1,ht.2.trans sr⟩) pos

theorem oscillation (A : ScaleArray K L) (E : PlaneEquation A.P)
    (both : ∀ r, ArmEnd K E.H E.d A.I r) (other : ∃ r, ArmEnd K (-E.H) (-E.d) A.I r) :
    Oscillation K A.P A.I E := by
  obtain ⟨_,_,_,_,_,sg,_⟩ := A.both 0 E 1 one_ne_zero
  rw [side_iff_access,access_curve] at sg
  obtain ⟨x,hx⟩ := sg.exists
  have off : K.curve x ∉ A.I := by
    intro on
    have p := A.pin.left.on_plane on
    rw [E.plane] at p
    change E.H (K.curve x) = E.d at p
    simp [p] at hx
  let S := Icc x (x+1) ∩ K.curve ⁻¹' A.I
  have lift (t : ℝ) (ht : K.curve t ∈ A.I) : ∃ u ∈ S, K.curve u = K.curve t := by
    let u := x + Int.fract (t-x)
    have hu : u ∈ Icc x (x+1) := ⟨le_add_of_nonneg_right (Int.fract_nonneg _),
      (add_lt_add_right (Int.fract_lt_one _) _).le⟩
    have e : K.curve u = K.curve t := by
      rw [show u = t - (⌊t-x⌋:ℝ) by unfold u Int.fract; ring]
      simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := t) ⌊t-x⌋
    exact ⟨u,⟨hu,show K.curve u ∈ A.I from e.symm ▸ ht⟩,e⟩
  obtain ⟨t,_,repr,_,many⟩ := A.pin.left
  obtain ⟨Y,hy,Z,hz,diff⟩ := not_subsingleton_iff.mp many
  obtain ⟨s,_,rfl⟩ := (show Y ∈ K.curve '' connectedComponentIn (K.curve ⁻¹' A.P) t
    from repr ▸ hy)
  obtain ⟨u,_,rfl⟩ := (show Z ∈ K.curve '' connectedComponentIn (K.curve ⁻¹' A.P) t
    from repr ▸ hz)
  obtain ⟨s',hs',es⟩ := lift s hy
  obtain ⟨u',hu',eu⟩ := lift u hz
  have ne : S.Nonempty := ⟨s',hs'⟩
  have hp := listed_closed A.pin.listed
  have cp : IsCompact S := isCompact_Icc.inter_right
    ((A.pin.left.isClosed hp).preimage K.continuous)
  obtain ⟨a,ha,first⟩ := cp.exists_isLeast ne
  obtain ⟨b,hb,last⟩ := cp.exists_isGreatest ne
  have ab : a < b := (first hb).lt_of_ne (by
    intro eq
    have e : s' = u' := by linarith only [eq,first hs',last hs',first hu',last hu']
    exact diff (es.symm.trans ((congrArg K.curve e).trans eu)))
  have xa : x < a := ha.1.1.lt_of_ne fun e => off (e.symm ▸ ha.2)
  have bx : b < x+1 := hb.1.2.lt_of_ne (by
    intro e
    have h : K.curve b ∈ A.I := hb.2
    rw [e,K.periodic] at h
    exact off h)
  have arc := A.pin.left.in_turn hp off ha.2 hb.2 ⟨xa,ab.trans bx⟩ ⟨xa.trans ab,bx⟩
  rw [uIcc_of_le ab.le] at arc
  have left (w : ℝ) (hw : w ∈ Ioo x a) : K.curve w ∉ A.I := fun h =>
    hw.2.not_ge (first (show w ∈ S from ⟨⟨hw.1.le,hw.2.le.trans ha.1.2⟩,h⟩))
  have right (w : ℝ) (hw : w ∈ Ioo b (x+1)) : K.curve w ∉ A.I := fun h =>
    hw.1.not_ge (last (show w ∈ S from ⟨⟨hb.1.1.trans hw.1.le,hw.2.le⟩,h⟩))
  refine ⟨a,b,⟨ab,by linarith only [xa,bx],arc,?_,
    exterior_left (both false) ha.2 xa left,exterior_right (both true) hb.2 bx right⟩,?_⟩
  · intro w hw
    obtain ⟨v,hv,e⟩ := lift w hw
    exact ⟨v,⟨first hv,last hv⟩,e⟩
  obtain ⟨r,hr⟩ := other
  cases r
  · exact Or.inl ((exterior_left hr ha.2 xa left).mono fun _ h => neg_lt_neg_iff.mp h)
  exact Or.inr ((exterior_right hr hb.2 bx right).mono fun _ h => neg_lt_neg_iff.mp h)

end
end Tame.Ray.Box.Common
