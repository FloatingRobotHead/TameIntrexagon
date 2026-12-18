module
public import DoubleBlocks

/-!
# A coordinate separating points of a triangle pair

Fix the coefficient of one vertex of the first triangle. The remaining
motion in that triangle is parallel to the opposite edge. A determinant
test makes that edge direction transverse to the second triangle, so
the remaining motion must vanish.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V}

private theorem combine_three [DecidableEq V] {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x : V → ℝ} (hx : x ∈ K.core {a,b,c}) (v : V → R3) :
    x a + (x b + x c) = 1 ∧
    combine v x = v a + x b • (v b - v a) + x c • (v c - v a) := by
  have total : x a + (x b + x c) = 1 := by
    simpa [Tower.Complex.mass,ab,ac,bc] using K.mass_one _ hx
  have small : combine v x = ∑ i ∈ ({a,b,c} : Finset V), x i • v i :=
    (Finset.sum_subset (Finset.subset_univ _) (fun i _ h => by rw [hx.2 i h,zero_smul])).symm
  refine ⟨total,?_⟩
  rw [small]
  simp only [Finset.sum_insert (show a ∉ ({b,c} : Finset V) by simp [ab,ac]),
    Finset.sum_insert (show b ∉ ({c} : Finset V) by simp [bc]),Finset.sum_singleton,
    show x a = 1 - (x b + x c) by linarith]
  module

theorem triple_pair (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) :
    ∃ i : V, ∀ x ∈ facePair K v S T, ∀ y ∈ facePair K v S T,
      x.1 i = y.1 i → x.1 = y.1 := by
  classical
  obtain ⟨j,i,k,ji,jk,ik,rfl⟩ := Finset.card_eq_three.mp hs
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp ht
  obtain ⟨_,_,ws,wt,dis,_,_⟩ := ok
  have far (u z : V) (hu : u ∈ ({j,i,k} : Finset V)) (hz : z ∈ ({a,b,c} : Finset V)) :
      u ≠ z := fun e => Finset.disjoint_left.mp dis hu (e.symm ▸ hz)
  have fa : a ≠ b ∧ a ≠ c ∧ a ≠ k := ⟨ab,ac,(far k a (by simp) (by simp)).symm⟩
  have fj : j ≠ b ∧ j ≠ c ∧ j ≠ k :=
    ⟨far j b (by simp) (by simp),far j c (by simp) (by simp),jk⟩
  have det : vol (v b - v a) (v c - v a) (v k - v j) ≠ 0 :=
    gen ⟨b,c,k,a,a,j,wt (by simp),wt (by simp),ws (by simp),bc,
      (far k b (by simp) (by simp)).symm,(far k c (by simp) (by simp)).symm,fa,fa,fj⟩
  refine ⟨i,?_⟩
  rintro x ⟨xs,xt,xe⟩ y ⟨ys,yt,ye⟩ same
  obtain ⟨mx,lx⟩ := combine_three ji jk ik xs v
  obtain ⟨my,ly⟩ := combine_three ji jk ik ys v
  have rx := (combine_three ab ac bc xt v).2
  have ry := (combine_three ab ac bc yt v).2
  have eq : (0 : R3) = (x.2 b-y.2 b) • (v b-v a) + (x.2 c-y.2 c) • (v c-v a) -
      (x.1 k-y.1 k) • (v k-v j) := by
    calc
      (0 : R3) = (combine v x.2 - combine v y.2) - (combine v x.1 - combine v y.1) :=
        by rw [xe,ye,sub_self]
      _ = _ := by rw [rx,ry,lx,ly,same]; module
  have z := (volume_coordinates eq det).2.2
  have samek : x.1 k = y.1 k := sub_eq_zero.mp (by simpa [vol] using z.symm)
  have samej : x.1 j = y.1 j := by linarith
  funext u
  by_cases h : u ∈ ({j,i,k} : Finset V)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact samej
    · exact same
    exact samek
  rw [xs.2 u h,ys.2 u h]

end
end WeakSakuma.Position
end
