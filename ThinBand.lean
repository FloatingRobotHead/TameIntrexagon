module
public import BandInterior
public import BandOpen
public import BandSide
public import BandShift

/-!
# Capping a thinner subannulus

Choose the direction in which all levels below the center miss the disk.
Compress the annulus into its middle half. A second reparametrization of
the original annulus moves the disk rim from the center to the new upper
edge. The new band pulls back into the exterior half and its center rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

namespace ThinBand

/-- Stretch the lower half to the first three quarters. -/
def stretch (t : I) : I :=
  ⟨min (3*t.val/2) ((1+t.val)/2),by
    exact ⟨le_min (by linarith [t.property.1]) (by linarith [t.property.1]),
      (min_le_right _ _).trans (by linarith [t.property.2])⟩⟩

theorem stretch_mono : StrictMono stretch := by
  intro a b h
  change a.val < b.val at h
  change min (3*a.val/2) ((1+a.val)/2) < min (3*b.val/2) ((1+b.val)/2)
  exact min_lt_min (by linarith) (by linarith)

theorem stretch_cont : Continuous stretch := by
  unfold stretch
  fun_prop

def mid (t : I) : I :=
  ⟨1/4+t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem mid_emb : IsEmbedding mid := by
  have m : StrictMono mid := by
    intro a b h
    change a.val < b.val at h
    change 1/4+a.val/2 < 1/4+b.val/2
    linarith
  exact ((show Continuous mid by unfold mid; fun_prop).isClosedEmbedding m.injective).isEmbedding

theorem mid_bounds (t : I) : 0 < mid t ∧ mid t < 1 := by
  change 0 < 1/4+t.val/2 ∧ 1/4+t.val/2 < 1
  constructor <;> linarith [t.property.1,t.property.2]

theorem mid_center : mid halfLevel = halfLevel := by
  ext
  norm_num [mid,halfLevel]

theorem stretch_top : stretch halfLevel = mid 1 := by
  ext
  norm_num [stretch,mid,halfLevel]

theorem from_lower (t : I) : ∃ a : I, a ≤ halfLevel ∧ stretch a = mid t := by
  let a : I := ⟨1/6+t.val/3,by constructor <;> linarith [t.property.1,t.property.2]⟩
  have h : a.val ≤ 1/2 := by dsimp [a]; linarith [t.property.2]
  refine ⟨a,h,Subtype.ext ?_⟩
  change min (3*a.val/2) ((1+a.val)/2) = 1/4+t.val/2
  rw [min_eq_left (by linarith : 3*a.val/2 ≤ (1+a.val)/2)]
  dsimp [a]
  ring

variable {γ : T → StandardDisk} {b : T × I → StandardDisk}
    {d : StandardDisk → StandardDisk}

theorem directed (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (ed : IsEmbedding d) (bd : ∀ s, d (diskBoundary s) = γ s)
    (off : ∀ s t, t < halfLevel → b (s,t) ∉ range d) :
    ∃ B : OneBand γ, ∀ s t, B.band (s,t) = b (s,mid t) := by
  have zero : stretch 0 = 0 := by ext; norm_num [stretch]
  have one : stretch 1 = 1 := by ext; norm_num [stretch]
  obtain ⟨G,eG,move,_⟩ :=
    band_shift eb stretch stretch_cont stretch_mono.injective zero one
  let A : T × I → StandardDisk := b ∘ Prod.map id mid
  have eA : IsEmbedding A := eb.comp (IsEmbedding.id.prodMap mid_emb)
  have cA : range (fun s => A (s,halfLevel)) = range γ := by
    change range (fun s => b (s,mid halfLevel)) = _
    rw [mid_center,center]
  have seam : range (fun s => A (s,1)) = range ((G ∘ d) ∘ diskBoundary) := by
    have eq : (fun s => A (s,1)) = G ∘ (fun s => b (s,halfLevel)) := by
      funext s
      change b (s,mid 1) = G (b (s,halfLevel))
      rw [move,stretch_top]
    rw [eq,range_comp,center,comp_assoc,range_comp,show d ∘ diskBoundary = γ from funext bd]
  have clean (z : StandardDisk) (hz : ‖z.val‖ < 1) : (G ∘ d) z ∉ range A := by
    rintro ⟨⟨s,t⟩,he⟩
    obtain ⟨a,le,ha⟩ := from_lower t
    have eq : b (s,a) = d z := by
      apply eG.injective
      rw [move,ha]
      exact he
    rcases le.eq_or_lt with rfl|lt
    · have h : d z ∈ range γ := center ▸ (show d z ∈ range (fun s => b (s,halfLevel)) from ⟨s,eq⟩)
      obtain ⟨u,hu⟩ := h
      exact no_edge hz u (ed.injective ((bd u).trans hu))
    exact off s a lt ⟨z,eq.symm⟩
  have outer (s : T) : diskBoundary s ∉ range (fun t => A (t,0)) := by
    rintro ⟨u,h⟩
    exact band_inside eb u (mid_bounds 0).1 (mid_bounds 0).2 s h
  exact ⟨OneBand.attach A eA cA (G ∘ d) (eG.comp ed) seam clean outer,fun _ _ => rfl⟩

end ThinBand

open ThinBand in
theorem thin_band {γ : T → StandardDisk} {b : T × I → StandardDisk}
    (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s) :
    ∃ (B : OneBand γ) (r : I → I), IsEmbedding r ∧ r halfLevel = halfLevel ∧
      (∀ t, 0 < r t ∧ r t < 1) ∧ (∀ s t, B.band (s,t) = b (s,r t)) := by
  obtain ⟨d,ed,bd⟩ := cap
  have seam : range (fun s => b (s,halfLevel)) = range (d ∘ diskBoundary) := by
    rw [show d ∘ diskBoundary = γ from funext bd,center]
  rcases band_side eb ed.isEmbedding seam with left|right
  · obtain ⟨B,h⟩ := ThinBand.directed eb center ed.isEmbedding bd left
    exact ⟨B,mid,mid_emb,mid_center,mid_bounds,h⟩
  let a : T × I → StandardDisk := b ∘ Prod.map id unitInterval.symm
  have flip : IsEmbedding unitInterval.symm := unitInterval.symmHomeomorph.isEmbedding
  have ea : IsEmbedding a := eb.comp (IsEmbedding.id.prodMap flip)
  have fix : unitInterval.symm halfLevel = halfLevel := by
    ext
    norm_num [unitInterval.coe_symm_eq,halfLevel]
  have ca : range (fun s => a (s,halfLevel)) = range γ := by
    change range (fun s => b (s,unitInterval.symm halfLevel)) = _
    rw [fix,center]
  have off (s : T) (t : I) (h : t < halfLevel) : a (s,t) ∉ range d := by
    have lt := unitInterval.strictAnti_symm h
    rw [fix] at lt
    exact right _ _ lt
  obtain ⟨B,h⟩ := ThinBand.directed ea ca ed.isEmbedding bd off
  refine ⟨B,unitInterval.symm ∘ mid,flip.comp mid_emb,?_,?_,h⟩
  · rw [comp_apply,mid_center,fix]
  intro t
  have p := unitInterval.strictAnti_symm (mid_bounds t).2
  have q := unitInterval.strictAnti_symm (mid_bounds t).1
  rw [unitInterval.symm_one] at p
  rw [unitInterval.symm_zero] at q
  exact ⟨p,q⟩

end
end WeakSakuma
end
