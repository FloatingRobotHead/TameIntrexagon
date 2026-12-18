module

public import TwoIntervals

@[expose] public section

/-! Finiteness of the large interval components of a section of the knot. -/
namespace Tame.Ray.Box
open Set Metric

/-- A finite set of sample times meets every arc whose endpoints are at
least ε apart. The same samples work in every period and for every section. -/
private theorem sample_long_arcs (K : Knot) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ a b : ℝ, a ≤ b → ε ≤ dist (K.curve a) (K.curve b) →
      ∃ s ∈ D, K.curve s ∈ K.curve '' Icc a b := by
  have compact : IsCompact (Icc (0 : ℝ) 2) := isCompact_Icc
  obtain ⟨δ,hδ,near⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous K.continuous.continuousOn) ε he
  let d := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  have small : d ≤ 1 := min_le_right _ _
  obtain ⟨D,_,fin,cover⟩ := compact.finite_cover_balls (half_pos hd)
  refine ⟨D,fin,?_⟩
  intro a b ab far
  let n := (⌊a⌋ : ℝ)
  have lo : n ≤ a := Int.floor_le a
  have hi : a < n + 1 := Int.lt_floor_add_one a
  have per (u : ℝ) : K.curve (u - n) = K.curve u := by
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := u) ⌊a⌋
  have length : d ≤ b - a := by
    by_contra! short
    have h := near (a-n) ⟨by linarith,by linarith⟩ (b-n) ⟨by linarith,by linarith⟩
      (by rw [Real.dist_eq,sub_sub_sub_cancel_right,abs_of_nonpos (sub_nonpos.mpr ab)]
          linarith [show d ≤ δ from min_le_left _ _])
    rw [per,per] at h
    exact far.not_gt h
  -- The first d units of the lifted interval fit in the sampling window.
  have mid : a - n + d/2 ∈ Icc (0 : ℝ) 2 := ⟨by linarith,by linarith⟩
  obtain ⟨s,hs,close⟩ := mem_iUnion₂.mp (cover mid)
  rw [mem_ball,Real.dist_eq,abs_lt] at close
  refine ⟨s,hs,s+n,⟨by linarith [close.2],by linarith [close.1]⟩,?_⟩
  simpa only [add_sub_cancel_right] using (per (s+n)).symm

theorem large_sections_finite (K : Knot) (P : Set Space) {ε : ℝ} (he : 0 < ε) :
    {I : Set Space | SectionInterval K P I ∧ ∃ x ∈ I, ∃ y ∈ I, ε ≤ dist x y}.Finite := by
  obtain ⟨D,fin,hit⟩ := sample_long_arcs K he
  apply (fin.image (fun s => connectedComponentIn (range K.curve ∩ P) (K.curve s))).subset
  rintro I ⟨⟨t,_,lift,spatial,_⟩,x,hx,y,hy,far⟩
  rw [lift] at hx hy
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  have sample : ∃ s ∈ D, K.curve s ∈ K.curve '' uIcc a b := by
    rcases le_total a b with ab|ba
    · rw [uIcc_of_le ab]
      exact hit a b ab far
    rw [uIcc_of_ge ba]
    exact hit b a ba (by rwa [dist_comm])
  obtain ⟨s,hs,mem⟩ := sample
  have sub := isPreconnected_connectedComponentIn.ordConnected.uIcc_subset ha hb
  have inside : K.curve s ∈ connectedComponentIn (range K.curve ∩ P) (K.curve t) := by
    rw [← spatial,lift]
    exact image_mono sub mem
  exact ⟨s,hs,(connectedComponentIn_eq inside).symm.trans spatial.symm⟩

end Tame.Ray.Box
