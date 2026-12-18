module

public import Rescale

@[expose] public section

/-! Choose three distinct mobile positions among the five surviving
vertices. The two selected positions are never used for a move. -/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

private theorem spare {t : Fin 6 → ℝ}
    (ord : t 0 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < t 5 ∧ t 5 < t 0 + 1)
    (a b x y : ℝ) :
    ∃ j : Fin 6, t j ≠ a ∧ t j ≠ b ∧ t j ≠ x ∧ t j ≠ y := by
  classical
  let f : Fin 5 → Fin 6 := ![0,2,3,4,5]
  have mono : StrictMono (t ∘ f) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact ord.1
    · exact ord.2.1
    · exact ord.2.2.1
    · exact ord.2.2.2.1
  let bad : Finset ℝ := {a,b,x,y}
  have few : bad.card ≤ 4 := by
    have e : (insert x ({y} : Finset ℝ)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have h : (insert b (insert x ({y} : Finset ℝ))).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ e)
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ h)
  have size : (Finset.univ.image (t ∘ f)).card = 5 := by
    rw [Finset.card_image_of_injective _ mono.injective]
    simp
  have escape : ¬ (Finset.univ.image (t ∘ f)) ⊆ bad :=
    fun h => by have u := (Finset.card_le_card h).trans few; omega
  obtain ⟨v,hv,out⟩ := Finset.not_subset.mp escape
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨f j,by simpa [bad] using out⟩

def threeMobile : Prop :=
  ∃ r s u : Fin 6, c.across (K.curve (c.t r)) ∧ c.across (K.curve (c.t s)) ∧
    c.t r ≠ c.t s ∧ c.t u ≠ c.t r ∧ c.t u ≠ c.t s ∧
    ∀ v ∈ ({r,s,u} : Set (Fin 6)), c.t v ≠ c.t (modelToCyclic c.i) ∧
      c.t v ≠ c.t (modelToCyclic c.j)

theorem three_mobile (free : c.freeLine)
    (ord : c.t 0 < c.t 2 ∧ c.t 2 < c.t 3 ∧ c.t 3 < c.t 4 ∧ c.t 4 < c.t 5 ∧ c.t 5 < c.t 0 + 1)
    (ai : K.curve (c.t (modelToCyclic c.i)) ∈ K.activeImage A.P)
    (aj : K.curve (c.t (modelToCyclic c.j)) ∈ K.activeImage A.P) : c.threeMobile := by
  obtain ⟨v,w,ne,av,aw⟩ := free.2.1
  rw [c.frame_points,c.frame_points] at ne
  rw [c.frame_points] at av aw
  obtain ⟨u,ui,uj,uv,uw⟩ := spare ord (c.t (modelToCyclic c.i)) (c.t (modelToCyclic c.j))
    (c.t (frameIndex v)) (c.t (frameIndex w))
  refine ⟨frameIndex v,frameIndex w,u,av,aw,fun e => ne (congrArg _ e),uv,uw,?_⟩
  have dis {t} (h : c.across (K.curve t)) :
      t ≠ c.t (modelToCyclic c.i) ∧ t ≠ c.t (modelToCyclic c.j) :=
    ⟨fun e => h.2.1 (e.symm ▸ ai),fun e => h.2.1 (e.symm ▸ aj)⟩
  rintro _ (rfl | rfl | h)
  · exact dis av
  · exact dis aw
  · obtain rfl : _ = u := h
    exact ⟨ui,uj⟩

def LineMoves : Prop := c.freeLine ∧ c.threeMobile ∧ ∃ B : c.Lateral, B.Synchronized

theorem line_moves (exc : c.exception)
    (ord : c.t 0 < c.t 2 ∧ c.t 2 < c.t 3 ∧ c.t 3 < c.t 4 ∧ c.t 4 < c.t 5 ∧ c.t 5 < c.t 0 + 1)
    (ai : K.curve (c.t (modelToCyclic c.i)) ∈ K.activeImage A.P)
    (aj : K.curve (c.t (modelToCyclic c.j)) ∈ K.activeImage A.P) : c.LineMoves := by
  have free := c.free_of_exception exc
  obtain ⟨B⟩ := c.lateral free
  exact ⟨free,c.three_mobile free ord ai aj,B,B.synchronized free⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
