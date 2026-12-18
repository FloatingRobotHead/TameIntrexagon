module
public import Statement

/-!
# Classification of proper connected sets of directions

A point missing from the directions provides a global angular coordinate
on the set. Compactness and connectedness make the lifted set a closed
interval. The coordinate is open, so its two endpoints are precisely the
directions outside the relative interior on the square.
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Function Topology unitInterval
noncomputable section

private def arcHomeo : I ≃ₜ ↥upperPlane.unit := by
  have h : Injective arc := by
    intro x y h
    simpa only [loopEq, Bool.false_eq_true, false_and, or_false] using (arc_eq x y).mp h
  have c : Continuous arc := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous fun t : I =>
      (max (-1 : ℝ) (min 1 (4*t.val-2)),min 1 (2-|4*t.val-2|))
    fun_prop
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective arc ⟨h,arc_surj⟩) c

private theorem square_cut {S : Set ↥fullPlane.unit} (proper : S ≠ univ) :
    ∃ h : OpenPartialHomeomorph ↥fullPlane.unit ℝ, S ⊆ h.source := by
  obtain ⟨x,hx⟩ := (ne_univ_iff_exists_notMem S).mp proper
  have eq : fullPlane.unit = Metric.sphere (0 : ℝ × ℝ) 1 := by
    ext p
    change p ∈ (univ : Set (ℝ × ℝ)) ∧ ‖p‖ = 1 ↔ _
    simp
  let s := (Homeomorph.setCongr eq).trans square.symm
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective (s x)
  refine ⟨s.transOpenPartialHomeomorph (AddCircle.openPartialHomeomorphCoe (1:ℝ) t).symm, ?_⟩
  rw [Homeomorph.transOpenPartialHomeomorph_source]
  intro y hy
  change s y ≠ (t : AddCircle (1:ℝ))
  exact fun k => hx ((s.injective (k.trans ht)) ▸ hy)

private theorem coord_interior {X : Type} [TopologicalSpace X] (h : OpenPartialHomeomorph X ℝ)
    {S : Set X} (sub : S ⊆ h.source) {x : X} (hx : x ∈ S) :
    x ∈ interior S ↔ h x ∈ interior (h '' S) := by
  constructor
  · intro xi
    have o := h.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans sub)
    exact interior_maximal (image_mono interior_subset) o (mem_image_of_mem _ xi)
  intro xi
  have inc : h '' S ⊆ h.symm.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact h.map_source (sub hz)
  have o := h.symm.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans inc)
  have back : h.symm '' interior (h '' S) ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv,rfl⟩ := interior_subset hu
    rwa [h.left_inv (sub hv)]
  exact interior_maximal back o ⟨_,xi,h.left_inv (sub hx)⟩

theorem arc_class {S : Set ↥fullPlane.unit} (closed : IsCompact S) (conn : IsPreconnected S)
    (proper : S ≠ univ) (op : (interior S).Nonempty) :
    ∃ e : ↥S ≃ₜ ↥upperPlane.unit, ∀ s : ↥S, s.val ∉ interior S ↔ (e s).val.2 = 0 := by
  obtain ⟨h,sub⟩ := square_cut proper
  have c := h.continuousOn.mono sub
  have compact := closed.image_of_continuousOn c
  have ne := (op.mono interior_subset).image h
  obtain ⟨a,lo⟩ := compact.exists_isLeast ne
  obtain ⟨b,hi⟩ := compact.exists_isGreatest ne
  have interval : h '' S = Icc a b :=
    Subset.antisymm (fun _ hy => ⟨lo.2 hy,hi.2 hy⟩)
      ((conn.image _ c).ordConnected.out lo.1 hi.1)
  have inner (s : ↥S) : s.val ∈ interior S ↔ h s.val ∈ Ioo a b := by
    rw [coord_interior h sub s.property, interval, interior_Icc]
  obtain ⟨u,hu⟩ := op
  have v := (inner ⟨u,interior_subset hu⟩).mp hu
  have lt := v.1.trans v.2
  let f : ↥S → ↥(Icc a b) := fun s => ⟨h s.val,by rw [← interval]; exact mem_image_of_mem _ s.property⟩
  have bij : Bijective f := by
    constructor
    · exact fun x y e => Subtype.ext (h.injOn (sub x.property) (sub y.property) (congrArg Subtype.val e))
    intro y
    obtain ⟨x,hx,eq⟩ := (show y.val ∈ h '' S by rw [interval]; exact y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp closed
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij)
    (show Continuous f from c.restrict.subtype_mk _)
  refine ⟨(e.trans (iccHomeoI a b lt)).trans arcHomeo, fun s => ?_⟩
  change s.val ∉ interior S ↔ (arc (iccHomeoI a b lt (f s))).val.2 = 0
  rw [arc_end,inner s]
  have coe : ∀ t : I, t = 0 ↔ t.val = 0 := fun _ => Subtype.ext_iff
  have coe' : ∀ t : I, t = 1 ↔ t.val = 1 := fun _ => Subtype.ext_iff
  rw [coe,coe',iccHomeoI_apply_coe,div_eq_zero_iff,div_eq_one_iff_eq (sub_pos.mpr lt).ne']
  have mem := (f s).property
  change h s.val ∈ Icc a b at mem
  change h s.val ∉ Ioo a b ↔ (h s.val - a = 0 ∨ b - a = 0) ∨ h s.val - a = b - a
  simp only [mem_Icc,mem_Ioo] at *
  grind

end
end WeakSakuma.Frontier
end
