module

public import HitSelection

@[expose] public section

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

/-- One pair of perturbations handles every noncollinear frame on all
the prescribed levels. Compactness is only required after restricting
to a closed part of the noncollinear locus. -/
theorem choose_hits_levels (K : Knot) {τ w ν : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (Hit : Bool → (FrameBase τ → ℝ → Model.Point) → Set Space → Set (FrameBase τ))
    (possible : ∀ i, MissPossible K hw hs ν (Hit i))
    {J : Type*} [Countable J] {L : J → Bool → ℝ}
    {C : Bool → FrameBase τ → ℝ} (cc : ∀ i, Continuous (C i))
    (sel : ∀ n x, (∀ i, growth K hw hs x i * C i x = L n i) → Selected K hw hs x) :
    ∃ E : Errors τ, (∀ i, Continuous (E i).uncurry) ∧
      (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) ∧
      (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) ∧
      ∀ n x, (∀ i, growth K hw hs x i * C i x = L n i) → ¬ CollinearFrame K hw hs x →
        ∀ P ∈ Support.planes K,
          SparseHits K w x P (x ∈ Hit false (E false) P) (x ∈ Hit true (E true) P) := by
  have closed : IsClosed {x : FrameBase τ | CollinearFrame K hw hs x} := by
    have e : {x : FrameBase τ | CollinearFrame K hw hs x} = {x | Rear.mark K hw hs x = 0} := by
      ext x
      exact (Rear.mark_zero K hw hs x).symm
    rw [e]
    exact isClosed_eq (Rear.mark_cont K hw hs) continuous_const
  obtain ⟨A,cA,sub,cover,_⟩ := closed.isOpen_compl.exists_iUnion_isClosed
  let T (p : J × ℕ) :=
    A p.2 ∩ {x | ∀ i, growth K hw hs x i * C i x = L p.1 i}
  have good : ∀ S ∈ range T, IsCompact S ∧ (∀ x ∈ S, ¬ CollinearFrame K hw hs x) ∧
      SparseClocks K w (Support.planes K) S := by
    rintro _ ⟨p,rfl⟩
    refine ⟨?_,fun _ hx => sub p.2 hx.1,fun x hx =>
      (sel p.1 x hx.2).2.2 (sub p.2 hx.1)⟩
    unfold T
    rw [setOf_forall]
    exact ((cA p.2).inter (isClosed_iInter fun i =>
      isClosed_eq ((growth_continuous K hw hs i).mul (cc i)) continuous_const)).isCompact
  obtain ⟨E,c,s,b,ok⟩ := choose_hits K hw hs Hit possible (range T) (countable_range T) good
  refine ⟨E,c,s,b,?_⟩
  intro n x eq off
  have mem : x ∈ ⋃ j, A j := by rw [cover]; exact off
  obtain ⟨j,hj⟩ := mem_iUnion.mp mem
  exact ok x (mem_sUnion.mpr ⟨T (n,j),mem_range_self _,hj,eq⟩)

end
end Tame.Ray.Box
