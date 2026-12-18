module

public import FrameMotion
public import FrameSign
public import FrameTube

/-!
# Local injectivity for the interpolated field on the double locus

At an endpoint the two outgoing chord signs are opposite. The volume
determined by each chord and the interpolated frame has sign opposite
to its chord sign. The two volumes thus meet the separation criterion
for a tube, including at the bend of the double curve.
-/
@[expose] public section
namespace WeakSakuma.Position.Decomposition
open Set Topology Function Tower
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}
    {D : Decomposition K v W Z} {G : Coords V → Coords V}

private theorem opposite {a b x y : ℝ} (ab : a * b < 0)
    (xa : x * a < 0) (yb : y * b < 0) : x * y < 0 := by
  have pos : 0 < x * y * (a * b) := by
    rw [mul_mul_mul_comm]
    exact mul_pos_of_neg_of_neg xa yb
  exact lt_of_not_ge fun h => pos.not_ge (mul_nonpos_of_nonneg_of_nonpos h ab.le)

private theorem chord_sign (h : D.Field u G) (i : Pieces K Z) {x y : Coords V}
    (ends : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    (ne : D.sign u i x y ≠ 0) :
    vol (combine v y.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) *
      D.sign u i x y < 0 := by
  obtain ⟨ok,s,t,_⟩ := D.data.info i
  obtain ⟨hx,hy,_⟩ := D.pair_of_ends i _ _ ends
  have mem : x ∈ segment ℝ (D.a i) (D.b i) := (D.seg i) ▸ hx
  exact frame_sign D.data.generic ok s t hx hy hx (h.2.1 i x mem) ne

theorem Field.tube (h : D.Field u G) (inj : u.Coherent K) :
    ∀ x ∈ Z, ∃ O ∈ 𝓝 (x,(0:ℝ),(0:ℝ)),
      InjOn (fun p : Coords V × ℝ × ℝ => combine v p.1.1 +
        p.2.1 • combine v (G p.1).1 + p.2.2 • combine v (G p.1).2)
        (O ∩ (Prod.fst ⁻¹' Z)) := by
  refine frame_tube D.a D.b D.cover D.meet (fun x => combine v x.1)
    (fun x => combine v (G x).1) (fun x => combine v (G x).2) ?_ ?_ ?_ ?_ ?_
  · intro i s t _ _ _
    exact mix_combine v s t (D.a i).1 (D.b i).1
  · intro i s t hs ht st
    simp only [h.2.2 i s t hs ht st]
    exact mix_combine v s t (G (D.a i)).1 (G (D.b i)).1
  · intro i s t hs ht st
    simp only [h.2.2 i s t hs ht st]
    exact mix_combine v s t (G (D.a i)).2 (G (D.b i)).2
  · intro i x hx
    obtain ⟨ok,s,t,_⟩ := D.data.info i
    have mem : x ∈ facePair K v i.val.1 i.val.2 := (D.seg i).symm ▸ hx
    have neg := frame_sign D.data.generic ok s t (D.left i) (D.right i) mem
      (h.2.1 i x hx) (D.nz inj i)
    exact left_ne_zero_of_mul neg.ne
  · intro i j ne x y z a b
    have neg := D.adjacent inj i j ne x y z a b
    exact opposite neg (chord_sign h i a (left_ne_zero_of_mul neg.ne))
      (chord_sign h j b (right_ne_zero_of_mul neg.ne))

end
end WeakSakuma.Position.Decomposition
end
