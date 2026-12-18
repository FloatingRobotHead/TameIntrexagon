module
public import PairZeros
public import FaceControl

/-!
# Number of nonzero coordinates at a double point

At the end of a face pair one point belongs to an open edge and
the other to an open triangle. Away from all coordinate zeros the
supports determine both triangles.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V} {x : (V → ℝ) × (V → ℝ)}

private theorem coeffs_full_core {z : V → ℝ} (hz : z ∈ K.core S)
    (full : ∀ i ∈ S, z i ≠ 0) : coeffs z = S := by
  ext i
  rw [coeffs_mem]
  exact ⟨fun n => by_contra (fun out => n (hz.2 _ out)),full i⟩

private theorem coeffs_partial_core {z : V → ℝ} (hz : z ∈ K.core S)
    (hs : S.card = 3) (some : ∃ i ∈ S, z i = 0 ∧ ∀ j ∈ S, j ≠ i → z j ≠ 0) :
    (coeffs z).card = 2 := by
  obtain ⟨i,hi,zero,rest⟩ := some
  have eq : coeffs z = S.erase i := by
    ext j
    rw [coeffs_mem,Finset.mem_erase]
    exact ⟨fun n => ⟨fun e => n (e.symm ▸ zero),by_contra (fun out => n (hz.2 _ out))⟩,
      fun h => rest j h.2 h.1⟩
  rw [eq,Finset.card_erase_of_mem hi,hs]

theorem pair_full_support (hx : x ∈ facePair K v S T)
    (missing : ¬ ((∃ i ∈ S, x.1 i = 0) ∨ (∃ i ∈ T, x.2 i = 0))) :
    coeffs x.1 = S ∧ coeffs x.2 = T :=
  ⟨coeffs_full_core hx.1 (fun i hi e => missing (.inl ⟨i,hi,e⟩)),
    coeffs_full_core hx.2.1 (fun i hi e => missing (.inr ⟨i,hi,e⟩))⟩

theorem pair_support_count (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (missing : (∃ i ∈ S, x.1 i = 0) ∨ (∃ i ∈ T, x.2 i = 0)) :
    ((coeffs x.1).card = 2 ∧ (coeffs x.2).card = 3) ∨
    ((coeffs x.1).card = 3 ∧ (coeffs x.2).card = 2) := by
  rcases pair_zeros gen ok hs ht hx with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · rcases missing with ⟨i,hi,e⟩|⟨i,hi,e⟩
    · exact (l i hi e).elim
    exact (r i hi e).elim
  · exact .inl ⟨coeffs_partial_core hx.1 hs l,by rw [coeffs_full_core hx.2.1 r,ht]⟩
  exact .inr ⟨by rw [coeffs_full_core hx.1 l,hs],coeffs_partial_core hx.2.1 ht r⟩

end
end WeakSakuma.Position
end
