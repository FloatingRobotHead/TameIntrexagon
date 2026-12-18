module

public import StrongBarrierPick
public import StrongRetag

@[expose] public section

/-!
# Continuation with one additional marked time

At the additional time the response avoids the removed frames. A
component that meets those frames cannot also meet the complementary
target, so the change of labels cannot create a new witness.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ)

theorem barrier_force {L : Time → PairLevel} {t₀ : Time} {Z : Set FourPoints}
    (resp : D.BarrierLimits f L t₀ Z) (cl : Continuous L) (cz : IsCompact Z)
    {ι : Type*} (T : ι → Set ↥(D.sweep f L))
    (t : ι → Time) (ht : ∀ i, (t i).val ∈ Ioo (0:ℝ) 1)
    (F : ι → ℕ → FrameField D.τ) (cf : ∀ a j i, Continuous (F a j i))
    (seam : ∀ a j i u d b r, F a j i ((u,topEdge d,b),r) = F a j i ((u,bottom d,b),r))
    {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0))
    (bound : ∀ a j i y, ∀ r ∈ Icc 0 (lastStation K), ‖F a j i (y,r)‖ ≤ δ j)
    (a₀ : ι) (time : t a₀ = t₀) (empty : ∀ j, F a₀ j = 0)
    {B : Set StageFrame} (cb : IsClosed B)
    (special : ∀ x ∈ T a₀, x.val ∈ B)
    (safe : ∀ C ⊆ D.sweep f L, IsConnected C → (C ∩ ({t₀} ×ˢ Z : Set StageFrame)).Nonempty →
      Disjoint C B)
    (key : ∀ (a : ι) (x : (D.vary f (L (t a))).S),
      (t a,vertices K D.w x.val.1) ∉ ({t₀} ×ˢ Z : Set StageFrame) →
      ∀ (φ : ℕ → ℕ) (z : ℕ → TestPoint D.τ), StrictMono φ → Tendsto z atTop (𝓝 x.val) →
      (∀ j, z j ∈ (D.vary f (L (t a))).shifted (observed (F a (φ j)) (t a) (z j).1) 1) →
      (⟨(t a,vertices K D.w x.val.1),((D.vary f (L (t a))).base x).property⟩ :
        ↥(D.sweep f L)) ∈ T a) : Continuation.Unavoidable T := by
  intro tag _ fibers
  have lc : IsLocallyConstant tag := IsLocallyConstant.iff_isOpen_fiber.mpr (fun i => (fibers i).isOpen)
  obtain ⟨g,cg,fixed,change⟩ := retag (D.sweep_compact f cl)
    (isCompact_singleton.prod cz) cb safe tag lc a₀
  obtain ⟨a,x,hg,out,φ,z,mono,tz,hit⟩ :=
    D.barrier_pick f resp cz g cg cl t ht F cf seam small bound a₀ fixed time empty
  let q : D.sweep f L := ⟨(t a,vertices K D.w x.val.1),((D.vary f (L (t a))).base x).property⟩
  have good : q ∈ T a := key a x out φ z mono tz hit
  refine ⟨q,?_⟩
  rcases change q with h|⟨h,bad⟩
  · exact (hg.symm.trans h) ▸ good
  exact (bad (special q ((hg.symm.trans h) ▸ good))).elim

end
end Tame.Ray.Box.ConeTest
