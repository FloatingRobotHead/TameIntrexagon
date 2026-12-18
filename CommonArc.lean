module

public import ArmEndInside
public import PositiveBase

@[expose] public section

/-!
# The two possible orders in a common planar section

A point outside the section cuts the parameter circle into a single
turn. Between any two points of the section in that turn the whole arc
stays in the section. Applying this to the two frame arcs leaves only
three possible angular labels for an active contact.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {P I : Set Space} {t : Fin 6 → ℝ} {L : Set (Set Space)}
    {A : ScaleArray K L} {m n k : ℕ}

/-- The direction is chosen so the four frame points occur in the
order W,Z,A,U after reading the frame in that direction. -/
def Band (K : Knot) (I : Set Space) (t : Fin 6 → ℝ) (rev : Bool) : Prop :=
  if rev then ∀ s ∈ Icc (t 0) (t 4), K.curve s ∈ I
  else ∀ s ∈ Icc (t 3) (t 1 + 1), K.curve s ∈ I

theorem either_band (hp : IsClosed P) (hi : SectionInterval K P I)
    (ord : StrictMono t) (len : t 5 < t 0 + 1)
    (front : ∀ s ∈ Icc (t 0) (t 1), K.curve s ∈ I)
    (rear : ∀ s ∈ Icc (t 3) (t 4), K.curve s ∈ I) :
    Band K I t false ∨ Band K I t true := by
  have au := ord (by decide : (0 : Fin 6) < 1)
  have uw := ord (by decide : (1 : Fin 6) < 3)
  have wz := ord (by decide : (3 : Fin 6) < 4)
  have za := (ord (by decide : (4 : Fin 6) < 5)).trans len
  by_cases h : ∀ s ∈ Icc (t 0) (t 4), K.curve s ∈ I
  · exact Or.inr h
  push Not at h
  obtain ⟨x,⟨ax,xz⟩,off⟩ := h
  have ux : t 1 < x := lt_of_not_ge (fun h => off (front _ ⟨ax,h⟩))
  have xw : x < t 3 := lt_of_not_ge (fun h => off (rear _ ⟨h,xz⟩))
  have u : K.curve (t 1 + 1) ∈ I := by rw [K.periodic]; exact front _ ⟨au.le,le_rfl⟩
  have w := rear _ ⟨le_rfl,wz.le⟩
  have b := hi.in_turn hp off w u ⟨xw,by linarith⟩ ⟨by linarith,by linarith⟩
  rw [uIcc_of_le (by linarith : t 3 ≤ t 1 + 1)] at b
  exact Or.inl b

theorem record_bands (same : A.I = A.J)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k)))
    {z : (A.test m n k).S}
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
    Band K A.I (A.clock6 z) false ∨ Band K A.I (A.clock6 z) true := by
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have arcs := (trim _ hz).1
  apply either_band (listed_closed A.pin.listed) A.pin.left fit.order fit.width
  · exact arcs false
  · rw [same]
    exact arcs true

private theorem flat (hp : IsClosed P) (hi : SectionInterval K P I)
    {a b x : ℝ} (arc : ∀ s ∈ Icc a b, K.curve s ∈ I) (l : a < x) (r : x < b) :
    K.curve x ∉ K.activeImage P := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp]
  intro h
  apply h.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [lt_mem_nhds l,gt_mem_nhds r] with s ls sr
  exact hi.on_plane (arc s ⟨ls.le,sr.le⟩)

theorem labels (hp : IsClosed P) (hi : SectionInterval K P I) (ord : StrictMono t)
    (len : t 5 < t 0 + 1) {rev : Bool} (band : Band K I t rev) {i : Fin 6}
    (act : K.curve (t (modelToCyclic i)) ∈ K.activeImage P) :
    if rev then i = 2 ∨ i = 4 ∨ i = 5 else i = 0 ∨ i = 1 ∨ i = 3 := by
  cases rev
  · change ∀ s ∈ Icc (t 3) (t 1 + 1), K.curve s ∈ I at band
    have au := ord (by decide : (0 : Fin 6) < 1)
    have zd := ord (by decide : (4 : Fin 6) < 5)
    have wz := ord (by decide : (3 : Fin 6) < 4)
    have z := flat hp hi band wz (by linarith)
    have d := flat hp hi band (wz.trans zd) (by linarith)
    have a := flat hp hi band (wz.trans (zd.trans len)) (by linarith)
    rw [K.periodic] at a
    fin_cases i <;> first | decide | exact (z act).elim | exact (d act).elim | exact (a act).elim
  · change ∀ s ∈ Icc (t 0) (t 4), K.curve s ∈ I at band
    have u := flat hp hi band (ord (by decide : (0 : Fin 6) < 1)) (ord (by decide))
    have v := flat hp hi band (ord (by decide : (0 : Fin 6) < 2)) (ord (by decide))
    have w := flat hp hi band (ord (by decide : (0 : Fin 6) < 3)) (ord (by decide))
    fin_cases i <;> first | decide | exact (u act).elim | exact (v act).elim | exact (w act).elim

end
end Tame.Ray.Box.Common
