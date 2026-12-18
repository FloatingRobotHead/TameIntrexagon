module

public import StrongGrid
public import ShapeLimit

@[expose] public section

/-!
# Separation in a time slice of the sweep

A connected subset can be replaced by its closure in the compact sweep.
The marked slice gives a covered point. Once the whole projection is in
one section, separation there gives separation in the time slice.
-/
namespace Tame.Ray.Box
open Set Topology Split
noncomputable section
variable {K : Knot}

theorem strong_grid_safe (D : ConeTest K) (f : Schedule D.τ)
    {G : Time → PairLevel} (cg : Continuous G)
    (cover : ∀ C ⊆ D.sweep f G, IsCompact C → IsConnected C →
      (∃ q ∈ C, q.2 ∈ Covered K) →
      ∃ P ∈ Support.planes K, Prod.snd '' C ⊆ InSection K P)
    {t₀ : Time} {Z : Set FourPoints} {R : ConeTest K}
    (sub : (D.vary f (G t₀)).B ⊆ R.B) (cov : R.B ⊆ Covered K)
    (sat : ∀ P ∈ Support.planes K, ∀ C ⊆ InSection K P, IsConnected C →
      (C ∩ (R.B ∩ Z)).Nonempty → Disjoint C (R.B \ Z)) :
    ∀ C ⊆ D.sweep f G, IsConnected C →
      (C ∩ ({t₀} ×ˢ Z : Set StageFrame)).Nonempty →
      Disjoint C ({t₀} ×ˢ ((D.vary f (G t₀)).B \ Z)) := by
  rintro C inside conn ⟨q,hq,ht,hz⟩
  have hq' : q.2 ∈ (D.vary f (G t₀)).B := by
    rw [← show q.1 = t₀ from ht]
    exact inside hq
  have cp := D.sweep_compact f cg
  have inc := closure_minimal inside cp.isClosed
  have compact := cp.of_isClosed_subset isClosed_closure inc
  obtain ⟨P,hp,section'⟩ := cover (closure C) inc compact conn.closure
    ⟨q,subset_closure hq,cov (sub hq')⟩
  have apart := sat P hp (Prod.snd '' closure C) section'
    (conn.closure.image _ continuous_snd.continuousOn)
    ⟨q.2,mem_image_of_mem _ (subset_closure hq),sub hq',hz⟩
  apply Set.disjoint_left.mpr
  rintro y hy ⟨_,inB,out⟩
  exact Set.disjoint_left.mp apart (mem_image_of_mem _ (subset_closure hy)) ⟨sub inB,out⟩

end
end Tame.Ray.Box
