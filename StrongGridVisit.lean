module

public import StrongGridSafe
public import StrongBarrierTargets
public import StrongChartsDef
public import StrongTransfer

@[expose] public section

/-!
# Visiting all ordinary targets while avoiding a removed patch

A shifted chart preserves the physical frame even on the test used
to remove the patch. The grid continuation therefore meets the
complement on that slice. This supplies a covered frame in the same
continuum as all the ordinary winners.
-/
namespace Tame.Ray.Box
open Set Topology Split
noncomputable section
variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}

theorem ConeTest.Removed.barrier {D B : ConeTest K} {f : Schedule D.τ}
    {G : Time → PairLevel} {t : Time} {Z : Set FourPoints}
    (patch : B.Removed Z) (chart : ConeTest.Chart (D.vary f (G t)) B)
    (budget : D.η = B.η) : ConeTest.Barrier D f G t Z := by
  obtain ⟨F,cf,bound,off,miss⟩ := patch.remove
  refine ⟨patch.compact,F,cf,?_,off,?_⟩
  · rw [budget]
    exact bound
  intro x hx
  exact (chart.shifted_vertices hx) ▸ miss (chart.f x) (chart.moved F 1 x hx)

theorem strong_grid_visit (series : Series T R)
    (A : ∀ n, (R n).Planes) (s : Finset ℕ) {m : ℕ} (hm : m ∈ s)
    (adj : FixedCharts T R) (no : ¬ HasTrefoilHexagon K)
    {Z : Set FourPoints} (patch : (R m).Removed Z) :
    ∃ P ∈ Support.planes K, ∃ C ⊆ InSection K P, IsConnected C ∧
      (∀ n ∈ s, (C ∩ (R n).winners (A n)).Nonempty) ∧
      (C ∩ ((R m).B \ Z)).Nonempty := by
  obtain ⟨D,f,lo,H,r,budget,_,fix,hT,charts,back,eqs,ctrl,_,response⟩ := adj s
  obtain ⟨G,t,k,cg,lg,ht,_,same,levels,cover⟩ :=
    strong_grid D f (T := T ∘ r) no eqs hT ctrl s
  let j (n : ℕ) := r (k n)
  have keep (n : ℕ) (hn : n ∈ s) : j n = n := by
    rw [show j n = r (k n) from rfl,same n hn,fix n hn]
  have chart (n : ℕ) : Nonempty (ConeTest.Chart (D.vary f (G (t n))) (R (j n))) := by
    rw [levels]
    exact charts (k n)
  have mark : ConeTest.Chart (D.vary f (G (t m))) (R m) :=
    Classical.choice (by simpa only [keep m hm] using chart m)
  have eq : (D.vary f (G (t m))).B = (R m).B := by
    apply Subset.antisymm mark.base_subset
    rw [levels]
    simpa only [Function.comp_apply,show r (k m) = m from keep m hm] using
      (show (R (r (k m))).B ⊆ (D.vary f (T (r (k m)))).B from back (k m))
  have closed : IsClosed ((D.vary f (G (t m))).B \ Z) := by
    rw [eq]
    exact patch.closed
  have cov := (series.marked m).covered no
  have safe := strong_grid_safe D f cg cover mark.base_subset cov patch.saturated
  obtain ⟨V,compact,conn,sub,hits,out⟩ :=
    D.barrier_targets f cg (response G cg lg).2 (fun i => R (j i))
      (fun i => (series.marked (j i)).reg) (fun i => A (j i)) t ht chart
      (ht m) (patch.barrier mark (budget m)) closed safe
  rw [eq] at out
  have anchor : ∃ q ∈ V, q.2 ∈ Covered K := by
    obtain ⟨v,⟨q,hq,e⟩,inB,_⟩ := out
    exact ⟨q,hq,e.symm ▸ cov inB⟩
  obtain ⟨P,p,inc⟩ := cover V sub compact conn anchor
  refine ⟨P,p,Prod.snd '' V,inc,conn.image _ continuous_snd.continuousOn,?_,out⟩
  intro n hn
  exact (congrArg (fun i => (Prod.snd '' V ∩ (R i).winners (A i)).Nonempty)
    (keep n hn)).mp (hits n)

end
end Tame.Ray.Box
