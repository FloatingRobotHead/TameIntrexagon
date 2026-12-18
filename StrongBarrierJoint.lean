module

public import StrongBarrierForce
public import StrongReachGlue
public import StrongReachOrd

@[expose] public section

/-!
# A common component meeting the ordinary targets and the allowed slice

Each level has all its continuous physical tests. One additional label
selects the marked slice, where the solution has to avoid the barrier.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ)

private abbrev Tasks (R : ℕ → ConeTest K) := Option (Σ n, (R n).Probe)

private def pullProbe (F : Field) : FrameField D.τ :=
  fun i y => F i (vertices K D.w y.1.2,y.2)

private theorem chart_probe {R : ConeTest K} (chart : Chart D R) (p : R.Probe)
    (x : D.S) (φ : ℕ → ℕ) (z : ℕ → TestPoint D.τ)
    (mono : StrictMono φ) (tz : Tendsto z atTop (𝓝 x.val))
    (hit : ∀ j, z j ∈ D.shifted (p.F (φ j)) 1) :
    ∃ y ∈ p.target, (R.base y).val = (D.base x).val := by
  let y : R.S := ⟨chart.f x.val,chart.original _ x.property⟩
  refine ⟨y,?_,chart.vertices_eq _ x.property⟩
  exact p.keep y φ (chart.f ∘ z) mono ((chart.cf.tendsto _).comp tz)
    (fun j => chart.moved (p.F (φ j)) 1 _ (hit j))

set_option maxHeartbeats 1000000 in
theorem barrier_core {G : Time → PairLevel} (cg : Continuous G)
    (R : ℕ → ConeTest K) (reg : ∀ n, (R n).Regular) (A : ∀ n, (R n).Planes)
    (t : ℕ → Time) (ht : ∀ n, (t n).val ∈ Ioo (0:ℝ) 1)
    (chart : ∀ n, Nonempty (Chart (D.vary f (G (t n))) (R n)))
    {t₀ : Time} {Z : Set FourPoints} (h₀ : t₀.val ∈ Ioo (0:ℝ) 1)
    (resp : D.BarrierLimits f G t₀ Z) (cz : IsCompact Z)
    (closed : IsClosed ((D.vary f (G t₀)).B \ Z))
    (safe : ∀ C ⊆ D.sweep f G, IsConnected C →
      (C ∩ ({t₀} ×ˢ Z : Set StageFrame)).Nonempty →
      Disjoint C ({t₀} ×ˢ ((D.vary f (G t₀)).B \ Z))) :
    ∃ V : Set StageFrame, IsCompact V ∧ IsConnected V ∧ V ⊆ D.sweep f G ∧
      (∀ n, ((Prod.snd '' V) ∩ (R n).winners (A n)).Nonempty) ∧
      ((Prod.snd '' V) ∩ ((D.vary f (G t₀)).B \ Z)).Nonempty := by
  classical
  let X := D.sweep f G
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (D.sweep_compact f cg)
  let B : Set StageFrame := {t₀} ×ˢ ((D.vary f (G t₀)).B \ Z)
  have cb : IsClosed B := isClosed_singleton.prod closed
  let T : Tasks R → Set X
    | none => Subtype.val ⁻¹' B
    | some a => {x : X |
      x.val.2 ∈ (fun y : (R a.1).S => ((R a.1).base y).val) '' a.2.target}
  have cl : ∀ a, IsClosed (T a) := by
    rintro (_|a)
    · exact cb.preimage continuous_subtype_val
    letI : CompactSpace (R a.1).S := isCompact_iff_compactSpace.mp (R a.1).compact
    exact (a.2.closed.isCompact.image (R a.1).base_cont.subtype_val).isClosed.preimage
      continuous_subtype_val.snd
  let atTime : Tasks R → Time
    | none => t₀
    | some a => t a.1
  have interior (a) : (atTime a).val ∈ Ioo (0:ℝ) 1 := by
    cases a with
    | none => exact h₀
    | some a => exact ht _
  let F : Tasks R → ℕ → FrameField D.τ
    | none => fun _ => 0
    | some a => fun j => D.pullProbe (a.2.F j)
  have cf (a j i) : Continuous (F a j i) := by
    cases a with
    | none => exact continuous_const
    | some a =>
      exact (a.2.cont j i).comp (((vertices_continuous K D.w).comp continuous_fst.snd).prodMk continuous_snd)
  have seam (a j i u d b r) : F a j i ((u,topEdge d,b),r) = F a j i ((u,bottom d,b),r) := by
    cases a
    · rfl
    simp only [F,pullProbe,vertices_seam]
  have small : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have bound (a j i y) (r) (hr : r ∈ Icc 0 (lastStation K)) :
      ‖F a j i (y,r)‖ ≤ tolerance j := by
    cases a with
    | none => exact show ‖(0:Space)‖ ≤ tolerance j by rw [norm_zero]; exact (tolerance_pos j).le
    | some a => exact a.2.bound j i _ (vertices_observed y.2) _ hr
  have force : Continuation.Unavoidable T := by
    apply D.barrier_force f resp cg cz T atTime interior F cf seam small bound none
      rfl (fun _ => rfl) cb (fun _ h => h) safe
    rintro (_|a) x out φ z mono tz hit
    · exact ⟨rfl,((D.vary f (G t₀)).base x).property,fun h => out ⟨rfl,h⟩⟩
    exact (D.vary f (G (t a.1))).chart_probe (Classical.choice (chart a.1)) a.2 x φ z mono tz hit
  obtain ⟨x,all⟩ := (Continuation.unavoidable_iff T cl).mp force
  let V := (Subtype.val : X → StageFrame) '' connectedComponent x
  have cv : IsCompact V := isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have seen {q : X} (hq : q ∈ connectedComponent x) : q.val.2 ∈ Prod.snd '' V :=
    mem_image_of_mem _ (mem_image_of_mem _ hq)
  refine ⟨V,cv,isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    by rintro _ ⟨q,_,rfl⟩; exact q.property,?_,?_⟩
  · intro n
    obtain ⟨b,bv,hb⟩ := (R n).survives_in (Subtype.val ⁻¹' (Prod.snd '' V))
      ((cv.image continuous_snd).isClosed.preimage continuous_subtype_val) (by
        intro p
        obtain ⟨q,hq,z,hz,ez⟩ := all (some ⟨n,p⟩)
        refine ⟨z,hz,?_⟩
        change ((R n).base z).val ∈ Prod.snd '' V
        exact (show ((R n).base z).val = q.val.2 from ez).symm ▸ seen hq)
    exact ⟨b.val,bv,b,(R n).survives_works (reg n) (A n) hb,rfl⟩
  obtain ⟨q,hq,hit⟩ := all none
  exact ⟨q.val.2,seen hq,(show q.val ∈ B from hit).2⟩

end
end Tame.Ray.Box.ConeTest
