module
public import BlendMotion
public import BlendLocal
public import BlendFlat
public import BlendPaste
public import MixedFrame
public import FlatAxes

/-!
# A transverse field with piecewise affine strips

The signed displacement vanishes at the center. Its restrictions to
affine pairs of levels have image in a finite union of planes, without
requiring a piecewise linear parameter on the double circle.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {Z : Set (Coords V)} {D : Decomposition K v W Z}
    {G : Coords V → Coords V} {L : Coords V × ℝ → Coords V}

def clippedTube (v : V → R3) (δ : ℝ) (L : Coords V × ℝ → Coords V)
    (p : Coords V × ℝ × ℝ) : R3 :=
  combine v p.1.1 + δ • combine v (L (p.1,p.2.1)).1 + δ • combine v (L (p.1,p.2.2)).2

theorem Decomposition.Blended.form (law : D.Blended G L) (δ : ℝ) (i : Pieces K Z)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1)
    (w : ℝ) (hw : w ∈ Icc (-1:ℝ) 1) :
    clippedTube v δ L ((1-t) • D.a i + t • D.b i,r,w) =
    joinMap δ (combine v (D.a i).1) (combine v (D.b i).1)
      (combine v (G (D.a i)).1) (combine v (G (D.b i)).1)
      (combine v (G (D.a i)).2) (combine v (G (D.b i)).2) t r w := by
  have fst (a : ℝ) (z : Coords V) : (a • z).1 = a • z.1 := rfl
  have snd (a : ℝ) (z : Coords V) : (a • z).2 = a • z.2 := rfl
  simp only [clippedTube,law i t ht r hr,law i t ht w hw,joinMap,blend,
    Prod.fst_add,Prod.snd_add,fst,snd,mix_combine]

def signedLevel (t : I) : ℝ := t.val - 1/2

theorem signedLevel_mem (t : I) : signedLevel t ∈ Icc (-1:ℝ) 1 := by
  unfold signedLevel
  constructor <;> linarith [t.property.1,t.property.2]

theorem Decomposition.Blended.flat_axes (law : D.Blended G L) (δ : ℝ)
    (x : T → Coords V) (mem : ∀ s, x s ∈ Z) :
    FlatAxes (clippedTube v δ L ∘ Prod.map x (Prod.map signedLevel signedLevel)) := by
  rintro a b ⟨c,d,ha⟩ ⟨e,f,hb⟩
  have all := flatCover_iUnion (fun i : Pieces K Z =>
    joinMap_flat δ (combine v (D.a i).1) (combine v (D.b i).1)
      (combine v (G (D.a i)).1) (combine v (G (D.b i)).1)
      (combine v (G (D.a i)).2) (combine v (G (D.b i)).2) (c-1/2) d (e-1/2) f)
  apply all.mono
  rintro _ ⟨⟨s,t⟩,rfl⟩
  obtain ⟨i,hx⟩ := mem_iUnion.mp (D.cover ▸ mem s : x s ∈ ⋃ i, segment ℝ (D.a i) (D.b i))
  obtain ⟨z,w,hz,hw,zw,h⟩ := hx
  have eq : x s = (1-w) • D.a i + w • D.b i := by rw [← h,show 1-w = z by linarith]
  refine mem_iUnion.mpr ⟨i,(w,t.val),?_⟩
  change joinMap δ _ _ _ _ _ _ w (c-1/2+d*t.val) (e-1/2+f*t.val) =
    clippedTube v δ L (x s,signedLevel (a t),signedLevel (b t))
  rw [eq,law.form δ i w ⟨hw,by linarith⟩ _ (signedLevel_mem _) _ (signedLevel_mem _)]
  rw [show signedLevel (a t) = c-1/2+d*t.val by unfold signedLevel; rw [ha]; ring,
      show signedLevel (b t) = e-1/2+f*t.val by unfold signedLevel; rw [hb]; ring]

end
end WeakSakuma.Position
end
