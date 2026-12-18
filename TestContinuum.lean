module

public import ConnectedLevels
public import PathTests
public import PathRays

@[expose] public section

/-! A compact connected family in the physical four-point frame space.
Project before taking components so a discontinuous choice of one of
several possible hits cannot split up a base. -/
namespace Tame.Ray.Split
open Set Box
noncomputable section

abbrev StageFrame := Time × (Fin 4 → Space)
def projectTest (K : Knot) {τ : ℝ} (w : ℝ) (y : Time × TestPoint τ) : StageFrame :=
  (y.1,vertices K w y.2.1)

theorem test_continuum (K : Knot) {τ w : ℝ} (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (ρ σ : ℝ) {c : ℝ} (hc : 0 < c) (δ p μ : ℝ) (κ : Time)
    (E : Errors τ) (ce : ∀ i, Continuous (E i).uncurry)
    (C : Bool → FrameBase τ → ℝ) (cc : ∀ i, Continuous (C i))
    (L : Time → Bool → ℝ) (cl : Continuous L)
    (force : ∀ F : Time × FrameBase τ → ℝ, Continuous F →
      (∀ s d u, F (s,topEdge d,u) = F (s,bottom d,u)) →
      (∀ x, F (0,x) < 0) → (∀ x, 0 < F (1,x)) →
      ∃ u z, z ∈ RawTest K hw hs ρ σ c δ p μ κ E C (L u) ∧ F (u,z.1) = 0) :
    ∃ U : Set StageFrame, IsCompact U ∧ IsConnected U ∧
      (∀ u : Time, ∃ y ∈ U, y.1 = u) ∧
      ∀ y ∈ U, ∃ z ∈ RawTest K hw hs ρ σ c δ p μ κ E C (L y.1), vertices K w z.1 = y.2 := by
  let S := {y : Time × TestPoint τ | y.2 ∈ RawTest K hw hs ρ σ c δ p μ κ E C (L y.1)}
  have cs : IsCompact S := path_compact K ht hw hs ρ σ hc δ p μ κ E ce C cc L cl
  have cp : Continuous (projectTest K (τ := τ) w) :=
    continuous_fst.prodMk ((vertices_continuous K w).comp continuous_snd.fst)
  have key : ∀ F : StageFrame → ℝ, Continuous F → (∀ y, y.1 = 0 → F y < 0) →
      (∀ y, y.1 = 1 → 0 < F y) → ∃ y ∈ projectTest K w '' S, F y = 0 := by
    intro F cf h0 h1
    let G (q : Time × FrameBase τ) := F (q.1,vertices K w q.2)
    have cg : Continuous G :=
      cf.comp (continuous_fst.prodMk ((vertices_continuous K w).comp continuous_snd))
    obtain ⟨u,z,hz,zero⟩ := force G cg
      (by intro s d a; unfold G; dsimp; rw [vertices_seam])
      (fun x => h0 _ rfl) (fun x => h1 _ rfl)
    exact ⟨_,⟨(u,z),hz,rfl⟩,zero⟩
  obtain ⟨U,sub,compact,conn,full⟩ := Continuation.connected_levels (cs.image cp) Prod.fst
    continuous_fst key
  refine ⟨U,compact,conn,full,?_⟩
  intro y hy
  obtain ⟨v,hv,rfl⟩ := sub hy
  exact ⟨v.2,hv,rfl⟩

end
end Tame.Ray.Split
