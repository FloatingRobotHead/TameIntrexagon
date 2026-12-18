module

public import AnchorLabels
public import PinnedCone
public import ArmEndBase

@[expose] public section

/-!
# A finite list of section labels for an anchor test

A single positive test gives a uniform lower bound for the chord of
each frame pair, including when the connecting subarc uses the other
direction around the parameter circle. Only finitely many components
in each listed plane can contain a chord that long.
-/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {D : ConeTest K}

def labelFrames (q : SectionLabel) : Set FourPoints :=
  {v | v 0 ∈ q.2.1 ∧ v 1 ∈ q.2.1 ∧ v 2 ∈ q.2.2 ∧ v 3 ∈ q.2.2}

def strongLabels (D : ConeTest K) : Set SectionLabel :=
  {q | q.1 ∈ Support.planes K ∧ SectionInterval K q.1 q.2.1 ∧ SectionInterval K q.1 q.2.2 ∧
    (D.B ∩ labelFrames q).Nonempty}

theorem PinnedCone.strongLabel {T : ℕ → PairLevel} {R : ℕ → ConeTest K}
    {P I J : Set Space} {b : ∀ n, (R n).B} (pin : PinnedCone T R P I J b) (n : ℕ) :
    (P,I,J) ∈ strongLabels (R n) :=
  ⟨pin.listed,pin.left,pin.right,(b n).val,(b n).property,pin.ends n _ mem_connectedComponent⟩

theorem Marked.strongPlanes (h : Marked D) :
    ∃ L : Set (Set Space), L.Finite ∧ L ⊆ Support.planes K ∧
      ∀ P ∈ Support.planes K, ∀ v ∈ D.B, v ∈ InPlane P → P ∈ L := by
  obtain ⟨f,_,fin,att,_⟩ := h.reg.lab
  refine ⟨range f ∩ Support.planes K,fin.inter_of_left _,inter_subset_right,?_⟩
  rintro P p v ⟨_,⟨z,hz,rfl⟩,e⟩ hv
  have on : Carries K D.w z.1 P := by
    unfold Carries
    rw [e]
    exact hv
  let x : ↥(Prod.fst '' D.S) := ⟨z.1,mem_image_of_mem _ hz⟩
  exact ⟨⟨x,attached_eq_of_grid (h.reg.good z hz) (h.one z hz) (att x) p on⟩,p⟩

private theorem chord_bound (D : ConeTest K) (i : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : FrameBase D.τ,
      ε ≤ dist (K.curve (start x i)) (K.curve (start x i + gap D.w x i)) := by
  by_cases ne : Nonempty (FrameBase D.τ)
  · let F (x : FrameBase D.τ) :=
      dist (K.curve (start x i)) (K.curve (start x i + gap D.w x i))
    have cf : Continuous F := (K.continuous.comp (start_continuous i)).dist
      (K.continuous.comp ((start_continuous i).add (gap_continuous D.w i)))
    obtain ⟨x,_,low⟩ := isCompact_univ.exists_isMinOn
      ⟨Classical.choice ne,mem_univ _⟩ cf.continuousOn
    have g := gap_mem D.hs x i
    refine ⟨F x,dist_pos.mpr ?_,fun y => low (mem_univ y)⟩
    exact knot_distinct K (lt_add_of_pos_right _ (D.hw.trans_le g.1))
      (add_lt_add_right (g.2.trans_lt (sub_lt_self _ D.hw)) _)
  exact ⟨1,one_pos,fun x => (ne ⟨x⟩).elim⟩

theorem ConeTest.pair_bound (D : ConeTest K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ D.B, ε ≤ dist (v 0) (v 1) ∧ ε ≤ dist (v 2) (v 3) := by
  obtain ⟨a,ha,sa⟩ := chord_bound D false
  obtain ⟨b,hb,sb⟩ := chord_bound D true
  refine ⟨min a b,lt_min ha hb,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact ⟨(min_le_left _ _).trans (sa x),(min_le_right _ _).trans (sb x)⟩

theorem Marked.strongLabels_finite (h : Marked D) : (strongLabels D).Finite := by
  obtain ⟨L,fin,_,anchor⟩ := h.strongPlanes
  obtain ⟨a,ha,bounds⟩ := D.pair_bound
  let big (P : Set Space) :=
    {I : Set Space | SectionInterval K P I ∧ ∃ x ∈ I, ∃ y ∈ I, a ≤ dist x y}
  have size (P) : (({P} : Set (Set Space)) ×ˢ big P ×ˢ big P).Finite :=
    (finite_singleton _).prod ((large_sections_finite K P ha).prod (large_sections_finite K P ha))
  apply (fin.biUnion (fun P _ => size P)).subset
  rintro ⟨P,I,J⟩ ⟨hp,si,sj,v,hv,p,q,r,s⟩
  have plane : v ∈ InPlane P := by
    intro i
    fin_cases i <;> first | exact si.on_plane p | exact si.on_plane q
                           | exact sj.on_plane r | exact sj.on_plane s
  exact mem_iUnion₂.mpr ⟨P,anchor P hp v hv plane,rfl,
    ⟨si,_,p,_,q,(bounds _ hv).1⟩,⟨sj,_,r,_,s,(bounds _ hv).2⟩⟩

end
end Tame.Ray.Box
