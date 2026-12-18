module

public import SweepTripleExtract

@[expose] public section

/-!
# The outer limit of moving frames

Allow the weight p to shrink simultaneously with μ. The limiting
longitudinal direction is now precisely the secant from A to W.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

structure OuterLimit (p : ℕ → ℝ) (b : Bool) (μ : ℕ → ℝ) (z : ℕ → Triple) where
  φ : ℕ → ℕ
  mono : StrictMono φ
  A : Space
  W : Space
  Z : Space
  a : ℝ
  v : ℝ
  g : ℝ
  ca : Tendsto (fun i => (z (φ i)).A) atTop (𝓝 A)
  cw : Tendsto (fun i => (z (φ i)).W) atTop (𝓝 W)
  cz : Tendsto (fun i => (z (φ i)).Z) atTop (𝓝 Z)
  nonzero : W-A ≠ 0
  order : 1 < a ∧ a < v ∧ v < g
  tracks : Converges (fun i => (z (φ i)).A) (fun i => (z (φ i)).U (p (φ i))) (fun i => (z (φ i)).T b)
    (fun i => (z (φ i)).P) (fun i => (z (φ i)).V) (fun i => (z (φ i)).G)
    (μ ∘ φ) (fun i => (z (φ i)).a) (fun i => (z (φ i)).v) (fun i => (z (φ i)).g)
    A (W-A) (transverse W Z b) a v g

theorem outer_extract {K : Knot} {p : ℕ → ℝ} {b : Bool} {d m u : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    (compact : IsCompact (range K.curve)) (hd : 0 < d) (hm : 0 < m)
    (pos : ∀ i, 0 < μ i) (small : Tendsto μ atTop (𝓝 0))
    (smallp : Tendsto p atTop (𝓝 0))
    (h : ∀ i, Valid K (p i) b d m u (μ i) (z i)) : Nonempty (OuterLimit p b μ z) := by
  let S := range K.curve
  let B := (S ×ˢ S ×ˢ S) ×ˢ Icc (1:ℝ) u ×ˢ Icc (1:ℝ) u ×ˢ Icc (1:ℝ) u
  have cmp : IsCompact B := (compact.prod (compact.prod compact)).prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let f (i : ℕ) := (((z i).A,(z i).W,(z i).Z),(z i).a,(z i).v,(z i).g)
  have mem (i) : f i ∈ B := by
    have hi := h i
    refine ⟨⟨hi.anchor,hi.rear,hi.tip⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,hi.last⟩⟩ <;>
      linarith only [hm,hi.start,hi.left,hi.right,hi.last]
  obtain ⟨⟨⟨A,W,Z⟩,a,v,g⟩,_,φ,mono,cv⟩ := cmp.tendsto_subseq (x := f) mem
  have ca : Tendsto (fun i => (z (φ i)).A) atTop (𝓝 A) := cv.fst_nhds.fst_nhds
  have cw : Tendsto (fun i => (z (φ i)).W) atTop (𝓝 W) := cv.fst_nhds.snd_nhds.fst_nhds
  have cz : Tendsto (fun i => (z (φ i)).Z) atTop (𝓝 Z) := cv.fst_nhds.snd_nhds.snd_nhds
  have sa : Tendsto (fun i => (z (φ i)).a) atTop (𝓝 a) := cv.snd_nhds.fst_nhds
  have sv : Tendsto (fun i => (z (φ i)).v) atTop (𝓝 v) := cv.snd_nhds.snd_nhds.fst_nhds
  have sg : Tendsto (fun i => (z (φ i)).g) atTop (𝓝 g) := cv.snd_nhds.snd_nhds.snd_nhds
  have cp : Tendsto (fun i => p (φ i)) atTop (𝓝 0) := smallp.comp mono.tendsto_atTop
  have cu : Tendsto (fun i => (z (φ i)).U (p (φ i))) atTop (𝓝 (W-A)) := by
    simpa only [Triple.U,longitudinal,sub_zero,one_smul,zero_smul,add_zero] using
      ((((tendsto_const_nhds (x := (1:ℝ))).sub cp).smul cw).add (cp.smul cz)).sub ca
  have ct : Tendsto (fun i => (z (φ i)).T b) atTop (𝓝 (transverse W Z b)) := by
    cases b
    · exact (cz.sub cw).neg
    · exact cz.sub cw
  have ne := norm_pos_iff.mp (hd.trans_le (ge_of_tendsto' cu.norm (fun i => (h (φ i)).axis)))
  have start : 1+m ≤ a := ge_of_tendsto' sa fun i => (h (φ i)).start
  have left := le_of_tendsto_of_tendsto' (sa.add_const m) sv (fun i => (h (φ i)).left)
  have right := le_of_tendsto_of_tendsto' (sv.add_const m) sg (fun i => (h (φ i)).right)
  exact ⟨⟨φ,mono,A,W,Z,a,v,g,ca,cw,cz,ne,⟨by linarith,by linarith,by linarith⟩,
    ⟨fun i => (h (φ i)).approx,fun i => pos (φ i),small.comp mono.tendsto_atTop,
      ca,cu,ct,sa,sv,sg⟩⟩⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
