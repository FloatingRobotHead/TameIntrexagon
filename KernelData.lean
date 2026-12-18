module

public import PairAvoid
public import Tame.LineAndPlane

@[expose] public section

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable {τ w : ℝ}

abbrev FramePair := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

def pairClock (w : ℝ) (i : FramePair) (x : FrameBase τ) :=
  (clock w x i.val.1, clock w x i.val.2)

theorem pairClock_continuous (w : ℝ) (i : FramePair) :
    Continuous (pairClock (τ := τ) w i) :=
  (clock_continuous w _).prodMk (clock_continuous w _)

def Completed (K : Knot) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : Prop :=
  ∃ a b : Time, let t := Split.orderedTimes hw hs x a b
                StrictMono t ∧ t 5 < t 0 + 1 ∧ SeparatedTriples K (K.curve ∘ t) ∧
                ∀ i, K.curve (t i) ∈ through K (wz K hw hs x)

def RegularAt (w : ℝ) (S : Set (FrameBase τ)) (x : FrameBase τ) : Prop :=
  ∀ i : FramePair, ∀ U ∈ 𝓝 x, pairClock w i x ∈ interior (pairClock w i '' (U ∩ S))

def FlatFrame (K : Knot) (w : ℝ) (x : FrameBase τ) : Prop :=
  ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧
    ∀ i, clock w x i ∈ interior (K.curve ⁻¹' {y | H y = d})

structure RegularFamily (K : Knot) (hw : 0 < w) (hs : w < 1/2) (S : Set (FrameBase τ)) : Prop where
  compact : IsCompact S
  nonempty : S.Nonempty
  regular : Dense {x : S | RegularAt w S x.val}
  complete : ∀ x ∈ S, Completed K hw hs x
  active : ∀ x ∈ S, ∀ j, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x))
  nonflat : ∀ x ∈ S, ¬ FlatFrame K w x

end
end Tame.Ray.Box
