module

public import PairAvoid
public import Tame.LineList
public import Tame.Continuum

@[expose] public section

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

def GoodRear (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : Prop :=
  (∀ j, vertices K w x j ∈ through K (wz K hw hs x)) → through K (wz K hw hs x) ∉ rationalLines K

def RearCuttable (hw : 0 < w) (hs : w < 1/2) (S : Set (FrameBase τ)) : Prop :=
  ∃ F : ℕ → Set (FrameBase τ),
    (∀ i, IsCompact (F i) ∧ IsTotallyDisconnected (F i) ∧ ∀ x ∈ F i, GoodRear K hw hs x) ∧
    ∀ T ⊆ S, (∀ i x, x ∈ T → x ∉ F i) → IsTotallyDisconnected T

end
end Tame.Ray.Box
