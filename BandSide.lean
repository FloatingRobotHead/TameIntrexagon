module

public import BandInterior
public import BandOpen

/-!
# The exterior side of an embedded band

A band through the rim of an embedded disk has a whole side outside
the disk. Each open half stays on one side of the rim by connectedness.
If both entered the disk, the band would pull back to an embedded band
in the standard disk whose middle circle met the boundary.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

/-- Once a connected set of levels on one side meets the disk, the
entire subband on those levels lies in its interior. -/
theorem band_side_in {b : T × I → StandardDisk} (eb : IsEmbedding b)
    {d : StandardDisk → StandardDisk} (ed : IsEmbedding d)
    (seam : range (fun s => b (s,halfLevel)) = range (d ∘ diskBoundary))
    {U : Set I} (hu : IsPreconnected U) (off : halfLevel ∉ U)
    {s : T} {t : I} (ht : t ∈ U) (hit : b (s,t) ∈ range d) :
    b '' (univ ×ˢ U) ⊆ range d \ range (d ∘ diskBoundary) := by
  have avoid : ∀ x ∈ b '' (univ ×ˢ U), x ∉ range (d ∘ diskBoundary) := by
    rw [← seam]
    rintro _ ⟨⟨u,v⟩,⟨_,hv⟩,rfl⟩ ⟨w,hw⟩
    have eq : halfLevel = v := congrArg Prod.snd (eb.injective hw)
    exact off (eq.symm ▸ hv)
  have hs : b (s,t) ∈ b '' (univ ×ˢ U) := ⟨(s,t),⟨mem_univ _,ht⟩,rfl⟩
  have conn := (isPreconnected_univ.prod hu).image b eb.continuous.continuousOn
  refine conn.subset_left_of_subset_union (embedded_disk_inside ed).1
    (isCompact_range ed.continuous).isClosed.isOpen_compl
    (disjoint_left.mpr fun _ h k => k h.1) ?_ ⟨_,hs,hit,avoid _ hs⟩
  intro x hx
  by_cases h : x ∈ range d
  · exact .inl ⟨h,avoid _ hx⟩
  exact .inr h

/-- At least one of the two sides of the band is outside the filling. -/
theorem band_side
    {b : T × I → StandardDisk} (eb : IsEmbedding b)
    {d : StandardDisk → StandardDisk} (ed : IsEmbedding d)
    (seam : range (fun s => b (s,halfLevel)) = range (d ∘ diskBoundary)) :
    (∀ s t, t < halfLevel → b (s,t) ∉ range d) ∨
    (∀ s t, halfLevel < t → b (s,t) ∉ range d) := by
  by_contra! h
  obtain ⟨⟨s,t,lt,hl⟩,⟨p,q,gt,hr⟩⟩ := h
  have left := band_side_in eb ed seam (isPreconnected_Iio (a := halfLevel))
    (lt_irrefl halfLevel) lt hl
  have right := band_side_in eb ed seam (isPreconnected_Ioi (a := halfLevel))
    (lt_irrefl halfLevel) gt hr
  have center (u : T) : b (u,halfLevel) ∈ range (d ∘ diskBoundary) := by
    rw [← seam]
    exact ⟨u,rfl⟩
  have mem (x : T × I) : ∃ z, d z = b x := by
    obtain ⟨u,v⟩ := x
    rcases lt_trichotomy v halfLevel with hu | rfl | hu
    · exact (left ⟨(u,v),⟨mem_univ _,hu⟩,rfl⟩).1
    · obtain ⟨r,e⟩ := center u
      exact ⟨diskBoundary r,e⟩
    · exact (right ⟨(u,v),⟨mem_univ _,hu⟩,rfl⟩).1
  choose f hf using mem
  have ef : IsEmbedding f := ed.of_comp_iff.mp (by rw [show d ∘ f = b from funext hf]; exact eb)
  obtain ⟨r,eq⟩ := center 0
  have lo : 0 < halfLevel := by change (0 : ℝ) < 1/2; norm_num
  have hi : halfLevel < 1 := by change (1 : ℝ)/2 < 1; norm_num
  exact band_inside ef 0 lo hi r (ed.injective ((hf _).trans eq.symm))

end
end WeakSakuma
