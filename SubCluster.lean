module

public import FiveSample
public import SubLimit

@[expose] public section

/-! Retain a fixed signed pair on an arbitrary increasing subsequence.
The extracted cluster stores the original records and the inclusion of
its chosen indices into that subsequence. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem subcluster (A : ScaleArray K L) (m n : ℕ) (E : PlaneEquation A.P)
    (i j : Fin 6) (a b : ℝ) (f : ℕ → ℕ) (mono : StrictMono f)
    (z : ∀ k, (A.test m n k).S) (ok : ∀ k, A.Signed E a b i j (z (f k))) :
    ∃ c : A.Cluster m n E a b, c.i = i ∧ c.j = j ∧ c.z = z ∧ ∀ k, ∃ j, c.φ k = f j := by
  obtain ⟨φ,x,l,sφ,sub,cx,cl,front,rear,W,Z,boundary⟩ :=
    A.control.sub_limit A.pos A.small m n z f mono
  let t (k) := A.clock6 (z (φ k))
  let r (k) := A.mark (z (φ k))
  have bt (k i) : t k i ∈ Icc (0:ℝ) 3 := by
    unfold t clock6 timesOf orderedTimes
    exact six_bounds (A.test m n (φ k)).ht _ _ _ _ _ _
  have br (k i) : r k i ∈ Icc 0 (lastStation K) := by
    cases i
    · exact (z (φ k)).property.2.2.2.1
    · exact (z (φ k)).property.2.2.2.2.1
  obtain ⟨ψ,_,u,v,sψ,_,ct,cr⟩ := retain K (fun _ => (i,j)) t r bt br
  have keep (k : ℕ) : A.Signed E a b i j (z (φ k)) := by
    obtain ⟨d,eq⟩ := sub k
    rw [eq]
    exact ok d
  exact ⟨⟨z,φ ∘ ψ,sφ.comp sψ,i,j,fun k => keep (ψ k),u,v,ct,cr,x,l,
    cx.comp sψ.tendsto_atTop,cl.comp sψ.tendsto_atTop,front,rear,W,Z,boundary⟩,
    rfl,rfl,rfl,fun k => sub (ψ k)⟩

end
end Tame.Ray.Box.ScaleArray
