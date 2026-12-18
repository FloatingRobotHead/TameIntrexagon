module

public import PathFamily

@[expose] public section

/-!
# Simultaneous cone tests on a square of positive levels

Choose the two weights and the model errors once for all marked levels.
The resulting data still allow time-dependent perturbations along every
continuous path in the square.
-/
namespace Tame.Ray.Box
open Set Split
noncomputable section

structure SquareReady {K : Knot} (D : ConeTest K) (lo H : ℝ) (T : ℕ → PairLevel) : Prop where
  eqs : TestEquations K D.hw D.hs lo H (fun l => (D.atLevel l).S) D.C
  ctrl : GridControl K D.hw D.hs T D.C
  sel : ∀ n, ∀ z ∈ (D.atLevel (T n)).S, Selected K D.hw D.hs z.1
  reg : ∀ n, (D.atLevel (T n)).Regular
  cross : ∀ G : Time → PairLevel, Continuous G → (∀ u i, G u i ∈ Icc lo H) → D.Crosses G
  bc : ∀ i x, D.C i x ∈ Icc (3/4 : ℝ) (5/4)
  ht : D.τ < 1/4
  hs : 0 < D.σ
  hp : 0 < D.p
  hm : 0 < D.μ
  hk : D.κ.val ∈ Ioo (0:ℝ) (1/2)
  hr : 0 < D.ρ

set_option maxHeartbeats 1400000 in
theorem cone_square {K : Knot} (h : ManyHits K (Option Bool))
    (no : ¬ HasTrefoilHexagon K) (bad : ¬ OpenPairs K) :
    ∃ H : ℝ, 0 < H ∧ H < 3/4 ∧ ∀ lo : ℝ, 0 < lo → lo ≤ H →
      ∀ T : ℕ → PairLevel, (∀ n, T n ∈ levelsIn lo H) →
        ∃ D : ConeTest K, SquareReady D lo H T := by
  obtain ⟨τ,σ,c,p,μ,ρ,δ,κ,ν,H,ht,hc,he,ht',hσ,hp,hm,hk,hν,hH,hH',hρ,go⟩ :=
    wide_path_cone_family K h
  refine ⟨H,hH,hH',?_⟩
  intro lo hlo le T inside
  obtain ⟨w,hw,hs,_,_,run⟩ := go lo hlo le
  have pos (n i) := hlo.trans_le (inside n i).1
  obtain ⟨C,cc,sc,bc,sel,_,ctrl,_⟩ :=
    choose_all_grid_weights K ht (fun _ => w) (fun _ => hw) (fun _ => hs) bad T pos
      (fun _ => ∅) (fun _ => countable_empty) (fun _ _ h => h.elim)
  obtain ⟨E,ce,se,be,sp⟩ :=
    level_selection (σ := σ) K ht hw hs hν hc p μ κ no (cc 0) (sel 0)
  obtain ⟨tests,_,cross⟩ := run E ce se be (C 0) (cc 0) (sc 0) (bc 0)
  let D : ConeTest K := ⟨τ,w,ρ,σ,c,δ,p,μ,κ,hw,hs,ht,hc,he,E,ce,C 0,cc 0,fun _ => H⟩
  have selected (n) : ∀ z ∈ (D.atLevel (T n)).S, Selected K D.hw D.hs z.1 :=
    fun z hz => sel 0 n z.1 hz.1
  refine ⟨D,?_,ctrl 0,selected,?_,cross,bc 0,ht',hσ,hp,hm,hk,hρ⟩
  · intro l hl z hz
    obtain ⟨r,ah⟩ := (tests l hl).2.2.2.2 z hz
    exact ⟨hz.1,⟨p,_,_,_,_,r.fit⟩,ah⟩
  intro n
  obtain ⟨compact,resp,strict,_,sol⟩ := tests (T n) (inside n)
  refine ⟨resp,fun z hz => (sol z hz).1,strict,?_,fun z hz => (selected n z hz).1⟩
  apply labelled_test compact (selected n)
  · exact fun z hz => ⟨p,_,_,_,_,(sol z hz).1.fit⟩
  · exact fun z hz => (sol z hz).2
  intro z hz
  obtain ⟨r,ah⟩ := sol z hz
  exact sp n z.1 hz.1 _ _ _ _ r ah

end
end Tame.Ray.Box
