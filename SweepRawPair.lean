module

public import SweepSpacing
public import SweepSeamCurve
public import ClosedTests

@[expose] public section

/-!
# Pairing independently chosen red and blue records

Use the first frame representative for both hits. The blue station
equation is transferred by periodicity; its progress and parameter gap
are unchanged. The new intercolor station gap comes from CrossSpacing.
-/
namespace Tame.Ray.Split
open Box Set
noncomputable section
variable {K : Knot} {τ w ρ σ c η p μ : ℝ} {hw : 0 < w} {hs : w < 1/2}
  {κ : Time} {E : Errors τ} {C : Bool → FrameBase τ → ℝ} {level : Bool → ℝ}

def splicePair (z w : TestPoint τ) : TestPoint τ :=
  (z.1,z.2.1,w.2.2.1,z.2.2.2.1,w.2.2.2.2)

theorem raw_splice (ht : 0 < τ) (he : 0 < η) (spacing : CrossSpacing K ρ τ σ η)
    {z v : TestPoint τ}
    (hz : z ∈ RawTest K hw hs ρ σ c η p μ κ E C level)
    (hv : v ∈ RawTest K hw hs ρ σ c η p μ κ E C level)
    (h₁ : first K z.1.1 = first K v.1.1) (h₂ : second K z.1.1 = second K v.1.1)
    (rays : pair K hw hs c η p μ κ E true z.1 = pair K hw hs c η p μ κ E true v.1) :
    splicePair z v ∈ RawTest K hw hs ρ σ c η p μ κ E C level := by
  obtain ⟨x,a,b,r,s⟩ := z
  obtain ⟨y,a',b',r',s'⟩ := v
  change first K x.1 = first K y.1 at h₁
  change second K x.1 = second K y.1 at h₂
  change pair K hw hs c η p μ κ E true x = pair K hw hs c η p μ κ E true y at rays
  obtain ⟨eq,travel_eq,prog⟩ := splice_chord ht h₁ h₂
  obtain ⟨levels,gaps,_,hr,_,red,_,pr,_⟩ := hz
  obtain ⟨_,gaps',_,_,hs',_,blue,_,ps⟩ := hv
  have hit : pair K hw hs c η p μ κ E true x s' = travel K (x.1,b') := by
    rw [rays,travel_eq]
    exact blue
  have good : Gaps x.1 a b' σ :=
    ⟨gaps.1,gaps.2.1,by rw [eq]; exact gaps'.2.2.1,gaps'.2.2.2⟩
  have prog' : ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) x.1 s' := by
    rw [prog]
    exact ps
  refine ⟨levels,good,?_,hr,hs',red,hit,pr,prog'⟩
  apply spacing x.1 a b' r s' good hr.1 hs'.1 pr prog'
  · change pair K hw hs c η p μ κ E false x r = travel K (x.1,a) at red
    rw [← red]
    exact close he _ _ _ _ _ _ _ _ _ _ _
  rw [← hit]
  exact close he _ _ _ _ _ _ _ _ _ _ _

end
end Tame.Ray.Split
