module

public import CommonRecord
public import ArcReplacement

@[expose] public section

/-!
# A full lift of a section with positive departures at both ends

Cut the parameter circle at one off-plane point. Inside the resulting
closed turn the section has a first and a last occurrence. Every lift
between them stays in the section, and every point has such a lift.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

structure FullArc (K : Knot) (P I : Set Space) (E : PlaneEquation P) (a b : ℝ) : Prop where
  lt : a < b
  short : b < a+1
  arc : ∀ s ∈ Icc a b, K.curve s ∈ I
  cover : ∀ t, K.curve t ∈ I → ∃ u ∈ Icc a b, K.curve u = K.curve t
  start : ∃ᶠ s in 𝓝 a, E.d < E.H (K.curve s)
  stop : ∃ᶠ s in 𝓝 b, E.d < E.H (K.curve s)

theorem canonical (A : ScaleArray K L) (E : PlaneEquation A.P)
    (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r) :
    ∃ a b, FullArc K A.P A.I E a b := by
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
  refine ⟨a,b,ab,by linarith only [xa,bx],arc,?_,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,e⟩ := lift w hw
    exact ⟨v,⟨first hv,last hv⟩,e⟩
  · have gap (w : ℝ) (hw : w ∈ Ioo x a) : K.curve w ∉ A.I := fun h =>
      hw.2.not_ge (first (show w ∈ S from ⟨⟨hw.1.le,hw.2.le.trans ha.1.2⟩,h⟩))
    exact (A.pin.left.first_marker hp E (only false) ha.2 xa gap).mono fun _ h => h.2
  · have gap (w : ℝ) (hw : w ∈ Ioo b (x+1)) : K.curve w ∉ A.I := fun h =>
      hw.1.not_ge (last (show w ∈ S from ⟨⟨hb.1.1.trans hw.1.le,hw.2.le⟩,h⟩))
    exact (A.pin.left.last_marker hp E (only true) hb.2 bx gap).mono fun _ h => h.2

end
end Tame.Ray.Box.Common
