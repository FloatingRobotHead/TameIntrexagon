module
public import ProjectedGerm
public import FlatResolve

/-!
# Affine transverse restrictions

Finite plane control for every affine traversal of the two transverse
coordinates persists when either coordinate is contracted or reversed
affinely. The circle coordinate is unrestricted.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

def FlatAxes (k : T × I × I → R3) : Prop :=
  ∀ a b : I → I, (∃ c d : ℝ, ∀ t : I, (a t).val = c + d*t.val) →
    (∃ c d : ℝ, ∀ t : I, (b t).val = c + d*t.val) →
    FlatCover (range (fun p : T × I => k (p.1,a p.2,b p.2))) 2

def AffineLevel (a : I → I) : Prop := ∃ c d : ℝ, ∀ t : I, (a t).val = c + d*t.val

theorem AffineLevel.comp {a b : I → I} (ha : AffineLevel a) (hb : AffineLevel b) :
    AffineLevel (a ∘ b) := by
  obtain ⟨c,d,ca⟩ := ha
  obtain ⟨e,g,cb⟩ := hb
  refine ⟨c + d*e,d*g,fun t => ?_⟩
  rw [comp_apply,ca,cb]
  ring

theorem FlatAxes.restrict {k : T × I × I → R3} {a b : I → I} (h : FlatAxes k)
    (ha : AffineLevel a) (hb : AffineLevel b) :
    FlatAxes (fun p : T × I × I => k (p.1,a p.2.1,b p.2.2)) :=
  fun u v hu hv => h (a ∘ u) (b ∘ v) (ha.comp hu) (hb.comp hv)

theorem FlatAxes.strips {X : Type} [TopologicalSpace X] {f : StandardDisk → X}
    {U : Set X} {γ η : T → StandardDisk} {q : X → R3}
    (g : LocalCrossing f U γ η) (h : FlatAxes (q ∘ g.chart)) (b : Bool) :
    FlatCover (range (fun p : T × I =>
      q (g.box b (p.1,Crossing.lo p.2,Crossing.hi p.2)))) 2 := by
  have l : AffineLevel Crossing.lo := ⟨0,1/2,fun t => by simp [Crossing.lo]; ring⟩
  have r : AffineLevel Crossing.hi := ⟨1/2,1/2,fun t => by simp [Crossing.hi]; ring⟩
  cases b
  · exact h _ _ l r
  · exact h _ _ r l

end
end WeakSakuma
end
