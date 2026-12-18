module
public import Sakuma

/-!
# Boundary of the terminal space in the lifted coordinates

The first coordinates detect the original boundary. The second
coordinates detect the new boundary where every lifted patch through
the point has its label exactly at the truncation threshold.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Radial
noncomputable section

namespace StarGraph
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n : ℕ} (L : StarGraph K f a n) {B : Stage ↥L.block}

theorem coordinate_strict (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) (i : Fin n) :
    a < (L.coordinates r x).2 i ↔ x ∈ L.piece B i ∧ a < (r.q x).val (L.v i) := by
  classical
  by_cases h : x ∈ L.enlarged r i
  · simp only [coordinates,if_pos h]
    obtain ⟨j,hj⟩ := L.piece_cover full x
    exact ⟨fun lt => ⟨L.mem_piece_of_meet tr r (h.2 j hj) hj lt.le,lt⟩,And.right⟩
  have hx : x ∉ L.piece B i := fun hi => h (L.piece_sub r i hi)
  simp [coordinates,h,hx,L.pos.not_gt]

end StarGraph

namespace Presentation.Rise
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    (H : P.Rise f)

theorem terminal_boundary (x : H.B.X) :
    x ∈ H.interiorSetᶜ ↔ H.r.q x ∈ P.openPartᶜ ∨ ∀ i, (H.L.coordinates H.r x).2 i ≤ 1/8 := by
  have reg := H.L.regular_iff H.last.full H.last.tracks H.r
    (StarGraph.large_coordinate H.L.pos (by norm_num) P.dim) x
  have strict := H.L.coordinate_strict H.last.full H.last.tracks H.r x
  have interior_iff : x ∈ H.interiorSet ↔ H.r.q x ∈ P.openPart ∧
      ∃ i, 1/8 < (H.L.coordinates H.r x).2 i :=
    and_congr Iff.rfl (reg.trans (exists_congr (fun i => (strict i).symm)))
  rw [mem_compl_iff,interior_iff,not_and_or]
  simp only [mem_compl_iff,not_exists,not_lt]

theorem terminal_boundary_mono
    (face : ∀ x y : ↥P.K.points, x ∈ P.openPartᶜ →
      (∀ i, x.val i = 0 → y.val i = 0) → y ∈ P.openPartᶜ)
    (x y : H.B.X) (bd : x ∈ H.interiorSetᶜ)
    (base : ∀ i, (H.L.coordinates H.r x).1 i = 0 → (H.L.coordinates H.r y).1 i = 0)
    (tie : ∀ i, (H.L.coordinates H.r x).2 i ≤ 1/8 → (H.L.coordinates H.r y).2 i ≤ 1/8) :
    y ∈ H.interiorSetᶜ := by
  apply (H.terminal_boundary y).mpr
  rcases (H.terminal_boundary x).mp bd with old|new
  · exact Or.inl (face _ _ old base)
  exact Or.inr (fun i => tie i (new i))

end Presentation.Rise
end
end WeakSakuma
end
