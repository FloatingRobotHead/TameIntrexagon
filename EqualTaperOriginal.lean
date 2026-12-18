module

public import ReflectMix

@[expose] public section

/-! At zero auxiliary displacement a corrected record with all four
corrections zero already solves the original equations. -/
namespace Tame.Ray.Box.ConeTest
open Set Split Lift
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem original {F : Field} {z : TestPoint D.τ} {n : Space}
    {r : Space → ℝ} {G : Field} (hz : z ∈ D.shifted F 1)
    (hit : D.AdjustedHits n (fun _ => r) G 0 z)
    (zero : ∀ i, r (vertices K D.w z.1 i) = 0) : z ∈ D.S := by
  have eq : correctedFrame n (fun _ => r) (vertices K D.w z.1) = vertices K D.w z.1 := by
    funext i
    simp only [correctedFrame,zero,zero_smul,add_zero]
  have vanish (i s) : D.shiftFrame n (fun _ => r) i z.1 s = 0 := by
    simp only [shiftFrame,eq,sub_self]
  obtain ⟨lev,gap,sep,hr,hs,_,_,prog⟩ := hz
  obtain ⟨red,blue⟩ := hit
  simp only [adjustedRay,vanish,add_zero,zero_smul,sub_zero] at red blue
  exact ⟨lev,gap,sep,hr,hs,red,blue,prog⟩

end
end Tame.Ray.Box.ConeTest
