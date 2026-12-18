module

public import SweepTripleFit
public import SweepTripleStraight

@[expose] public section

/-!
# Diagonal extraction of an alternating triple

Extract only the three frame vertices and the three station factors.
The curve contacts then converge to the ordered points of the same line.
The two first-order inequalities remain available through
`Sweep.Limit.tracks` for every choice of coordinates.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

structure Triple where
  A : Space
  W : Space
  Z : Space
  P : Space
  V : Space
  G : Space
  a : ℝ
  v : ℝ
  g : ℝ

def Triple.U (z : Triple) (p : ℝ) := longitudinal z.A z.W z.Z p
def Triple.T (z : Triple) (b : Bool) := transverse z.W z.Z b

structure Valid (K : Knot) (p : ℝ) (b : Bool) (d m u μ : ℝ) (z : Triple) : Prop where
  anchor : z.A ∈ range K.curve
  rear : z.W ∈ range K.curve
  tip : z.Z ∈ range K.curve
  axis : d ≤ ‖z.U p‖
  start : 1 + m ≤ z.a
  left : z.a + m ≤ z.v
  right : z.v + m ≤ z.g
  last : z.g ≤ u
  approx : Approximates z.A (z.U p) (z.T b) z.P z.V z.G μ z.a z.v z.g

structure Limit (p : ℝ) (b : Bool) (μ : ℕ → ℝ) (z : ℕ → Triple) where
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
  nonzero : longitudinal A W Z p ≠ 0
  order : 1 < a ∧ a < v ∧ v < g
  tracks : Converges (fun i => (z (φ i)).A) (fun i => (z (φ i)).U p) (fun i => (z (φ i)).T b)
    (fun i => (z (φ i)).P) (fun i => (z (φ i)).V) (fun i => (z (φ i)).G)
    (μ ∘ φ) (fun i => (z (φ i)).a) (fun i => (z (φ i)).v) (fun i => (z (φ i)).g)
    A (longitudinal A W Z p) (transverse W Z b) a v g

theorem extract {K : Knot} {p : ℝ} {b : Bool} {d m u : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    (compact : IsCompact (range K.curve)) (hd : 0 < d) (hm : 0 < m)
    (pos : ∀ i, 0 < μ i) (small : Tendsto μ atTop (𝓝 0))
    (h : ∀ i, Valid K p b d m u (μ i) (z i)) : Nonempty (Limit p b μ z) := by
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
  have cu : Tendsto (fun i => (z (φ i)).U p) atTop (𝓝 (longitudinal A W Z p)) :=
    ((cw.const_smul (1-p)).add (cz.const_smul p)).sub ca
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
