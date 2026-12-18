module

public import PinData
public import AllGrid
public import Coalescent

@[expose] public section

/-! One choice on all positive levels. The full six-point sparsity
argument is needed only on the reference slice to obtain a finite set of
candidate planes. A single pair of changes on this slice extends to all
widths using physical gaps. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

def BoundaryControl {K : Knot} {L : Set (Set Space)} (d : PinData K L) : Prop :=
  ∀ n (x : FrameBase d.τ) (l : LineParam), (x.2 false).val = 0 →
    (x.2 true).val ∈ Ioo (0:ℝ) 1 → (∀ k, vertices K 0 x k ∈ through K l) →
    Rear.boundaryKey K x l ∈ Rear.PhysicalSlice K d.hw d.hs (fun b => d.C b true) true
      (d.T n true) → Rear.BoundaryStraddling K L x l


/-- A common set of model constants and the actual two-color ray
equations on all charts. The six-contact sparsity certificate is on the first box. -/
def FromRays {K : Knot} {L : Set (Set Space)} (d : PinData K L) : Prop :=
  ∃ (σ c p μ ρ δ : ℝ) (κ : Time) (ν : ℝ) (E : ℕ → Errors d.τ),
    0 < σ ∧ 0 < c ∧ 0 < p ∧ 0 < μ ∧ 0 < ρ ∧ 0 < δ ∧ κ.val ∈ Ioo 0 (1/2) ∧ 0 < ν ∧
    (∀ k i, Continuous (E k i).uncurry) ∧
    (∀ k i b u, E k i (topEdge b,u) = E k i (bottom b,u)) ∧
    (∀ k i x, ∀ r ∈ Icc 0 (lastStation K), ‖E k i x r‖ < ν) ∧
    (∀ k l, d.S k l = RawTest K (d.hw k) (d.hs k) ρ σ c δ p μ κ (E k) (d.C k) l) ∧
    (∀ k l, l ∈ levelsIn (d.lo k) d.H → ∀ z ∈ d.S k l,
      Realized K (d.hw k) (d.hs k) σ c p μ κ (E k) z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∧
    (∀ n, d.T n ∈ levelsIn (d.lo 0) d.H → Labelled K (d.hw 0) (d.hs 0) (d.S 0 (d.T n))) ∧
    (∀ k, GridControl K (d.hw k) (d.hs k) d.T (d.C k))

set_option maxHeartbeats 3000000 in
theorem pin_all_positive {K : Knot} (h : ManyHits K (Option Bool))
    (no : ¬ HasTrefoilHexagon K) (bad : ¬ OpenPairs K) {L : Set (Set Space)}
    (cl : L.Countable) : ∃ d : PinData K L, FromRays d ∧ BoundaryControl d := by
  obtain ⟨τ,σ,c,p,μ,ρ,δ,κ,ν,H,ht,ht',hσ,hc,hp,hm,hk,hν,hH,hH',hρ,hδ,go⟩ :=
    wide_path_family_forward K h
  obtain ⟨lo,T,a,pos,bound,anti,cofinal,first,inside,dense⟩ := test_sequence hH
  choose W hw hs trim cap all using fun k => go (lo k) (pos k) (bound k)
  have corner (k : ℕ) : T 0 ∈ levelsIn (lo k) H := by
    rw [first]
    exact fun _ => ⟨bound k,le_rfl⟩
  have tpos (n i) := (pos (a n)).trans_le (inside n i).1
  choose A ca sa cover using fun k => Rear.straddling_cover K (hw k) (hs k) ht L cl
  obtain ⟨D,cd,sd,lim⟩ := Rear.coalescent_cover K ht L cl
  let R (k : ℕ) := A k ∪ D
  have rc (k) : (R k).Countable := (ca k).union cd
  have rt (k) : ∀ U ∈ R k, IsCompact U ∧ IsTotallyDisconnected U :=
    fun U hU => hU.elim (sa k U) (sd U)
  obtain ⟨C,cc,sc,bc,sel,single,ctrl,compat,miss⟩ :=
    choose_all_grid_weights K ht W hw hs bad T tpos R rc rt
  obtain ⟨E₀,c₀,s₀,b₀,sp⟩ := level_selection (σ := σ) K ht (hw 0) (hs 0) hν hc p μ κ
    no (cc 0) (sel 0)
  obtain ⟨E,e₀,ce,se,be,tr⟩ := extend_errors (ρ := ρ) (σ := σ) (c := c) (δ := δ)
    (p := p) (μ := μ) (κ := κ) hw hs cap bc compat c₀ s₀ b₀
  let S := fun k l => RawTest K (hw k) (hs k) ρ σ c δ p μ κ (E k) (C k) l
  have run (k) := all k (E k) (ce k) (se k) (be k) (C k) (cc k) (sc k) (bc k)
  have compact : ∀ k l, l ∈ levelsIn (lo k) H → IsCompact (S k l) :=
    fun k l hl => ((run k).1 l hl).1
  have reach (k) : Reaches K (W k) (lo k) H (S k) := (run k).2
  have eqs (k) : TestEquations K (hw k) (hs k) (lo k) H (S k) (C k) := by
    intro l hl z hz
    obtain ⟨r,ah⟩ := ((run k).1 l hl).2.2 z hz
    exact ⟨hz.1,⟨p,_,_,_,_,r.fit⟩,ah⟩
  have labels (n : ℕ) (hn : T n ∈ levelsIn (lo 0) H) : Labelled K (hw 0) (hs 0) (S 0 (T n)) := by
    obtain ⟨compact0,_,sol⟩ := (run 0).1 (T n) hn
    apply labelled_test compact0
    · exact fun z hz => sel 0 n z.1 hz.1
    · exact fun z hz => ⟨p,_,_,_,_,(sol z hz).1.fit⟩
    · exact fun z hz => (sol z hz).2
    intro z hz
    obtain ⟨r,ah⟩ := sol z hz
    rw [e₀] at r
    exact sp n z.1 hz.1 _ _ _ _ r ah
  have label := labels 0 (corner 0)
  obtain ⟨P,hP,span,B,sub,cb,conn,hits⟩ :=
    global_visit hw hs no anti corner inside ctrl sel eqs compact reach tr label
  have closed (k) : IsClosed {l | ∃ z ∈ S k l, vertices K (W k) z.1 ∈ B} :=
    (raw_hits_compact (hw := hw k) (hs := hs k) (ρ := ρ) (σ := σ) (δ := δ)
      (p := p) (μ := μ) (κ := κ) ht hc (ce k) (cc k)
      (cb.isClosed.preimage (vertices_continuous K (W k)))).isClosed
  have visit := fill_levels cb dense closed hits
  have straddle (k n i x) (he : growth K (hw k) (hs k) x i * C k i x = T n i) :
      Rear.Straddling K (hw k) (hs k) L x := by
    apply cover k x
    intro h
    obtain ⟨U,hu,hx⟩ := mem_sUnion.mp h
    exact single k n i x he (mem_sUnion.mpr ⟨U,Or.inl hu,hx⟩)
  have anc (z) (hz : z ∈ S 0 (T 0)) (inB : vertices K (W 0) z.1 ∈ B) :
      SparseSix K (timesOf (hw 0) (hs 0) z) P :=
    sparse_grid_test (ctrl 0) (eqs 0) 0 (corner 0) label hz hP (fun i => (sub inB i).2)
  have de (k) : levelsIn (lo k) H ⊆ closure (range T) :=
    (dense k).trans (closure_mono (image_subset_range _ _))
  refine ⟨⟨τ,H,ht,ht',hH,hH',lo,pos,bound,cofinal,W,hw,hs,trim,C,cc,sc,bc,compat,
    T,first,fun n i => ⟨tpos n i,(inside n i).2⟩,de,straddle,sel,S,eqs,reach,tr,compact,
    P,hP,span,B,sub,cb,conn,visit,anc⟩,?_,?_⟩
  · exact ⟨σ,c,p,μ,ρ,δ,κ,ν,E,hσ,hc,hp,hm,hρ,hδ,hk,hν,ce,se,be,fun _ _ => rfl,
      fun k l hl z hz => (((run k).1 l hl).2.2 z hz).1,labels,ctrl⟩
  intro n x l front rear col key
  apply lim x l front rear col
  intro h
  obtain ⟨U,hu,hx⟩ := mem_sUnion.mp h
  apply Set.disjoint_left.mp (miss n true 0 U (Or.inr hu)) key
  exact ⟨_,hx,Rear.physicalKey_boundaryKey K (W 0) x l⟩

end
end Tame.Ray.Box
