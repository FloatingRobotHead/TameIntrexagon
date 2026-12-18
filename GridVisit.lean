module

public import GridChoice
public import GridPath
public import SquarePin

@[expose] public section

/-! Each finite family of grid tests can be visited in a single plane.
The plane at the initial level is one of a fixed finite list. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w lo hi : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {S : PairLevel → Set (TestPoint τ)} {T : ℕ → PairLevel} {C : Bool → FrameBase τ → ℝ}

def TestFrames (K : Knot) (w : ℝ) (S : PairLevel → Set (TestPoint τ)) (l : PairLevel) :=
  vertices K w '' (Prod.fst '' S l)

def Visited (K : Knot) (w lo hi : ℝ) (S : PairLevel → Set (TestPoint τ)) : Set FourPoints :=
  {v | ∃ l ∈ levelsIn lo hi, ∃ z ∈ S l, vertices K w z.1 = v}

def TestEquations (K : Knot) (hw : 0 < w) (hs : w < 1/2) (lo hi : ℝ)
    (S : PairLevel → Set (TestPoint τ)) (C : Bool → FrameBase τ → ℝ) : Prop :=
  ∀ l ∈ levelsIn lo hi, ∀ z ∈ S l,
    (∀ i, growth K hw hs z.1 i * C i z.1 = l i) ∧
    HasFit K (timesOf hw hs z) ∧ AheadHits K z.1 z.2.1 z.2.2.1

theorem fit_completed {z : TestPoint τ} (fit : HasFit K (timesOf hw hs z))
    (ahead : AheadHits K z.1 z.2.1 z.2.2.1) (cf : CollinearFrame K hw hs z.1) :
    CompletedForward K hw hs z.1 := by
  obtain ⟨_,_,_,_,_,f⟩ := fit
  exact ⟨z.2.1,z.2.2.1,f.order,f.width,f.separated,all_on_frame_line f cf,ahead⟩

theorem attached_eq_of_grid {x : FrameBase τ} {P Q : Set Space}
    (good : GoodRear K hw hs x)
    (one : CollinearFrame K hw hs x → AtMostOne K (vertices K w x))
    (ap : Attached K hw hs x Q) (hp : P ∈ Support.planes K) (on : Carries K w x P) :
    Q = P := by
  by_cases cf : CollinearFrame K hw hs x
  · exact unique_carrier good one (ap.listed_of_collinear good cf) hp ap.onFrame on
  exact ap.unique ⟨plane_of_listed hp,on,fun h => (cf h).elim⟩ good

theorem at_grid_test (ctrl : GridControl K hw hs T C)
    (eqs : TestEquations K hw hs lo hi S C) (n : ℕ) (hn : T n ∈ levelsIn lo hi)
    {z : TestPoint τ} (hz : z ∈ S (T n)) :
    GoodRear K hw hs z.1 ∧
      (CollinearFrame K hw hs z.1 → AtMostOne K (vertices K w z.1)) := by
  obtain ⟨_,_,_,atLevel⟩ := ctrl
  obtain ⟨eq,fit,ahead⟩ := eqs _ hn z hz
  obtain ⟨g,one⟩ := atLevel n false z.1 (eq false)
  exact ⟨g,fun cf => (one (fit_completed fit ahead cf) cf).1⟩

theorem sparse_grid_test (ctrl : GridControl K hw hs T C)
    (eqs : TestEquations K hw hs lo hi S C) (n : ℕ) (hn : T n ∈ levelsIn lo hi)
    (label : Labelled K hw hs (S (T n))) {z : TestPoint τ} (hz : z ∈ S (T n))
    {P : Set Space} (hp : P ∈ Support.planes K) (on : Carries K w z.1 P) :
    SparseSix K (timesOf hw hs z) P := by
  obtain ⟨g,one⟩ := at_grid_test ctrl eqs n hn hz
  obtain ⟨f,_,_,att,sp,_⟩ := label
  let x : ↥(Prod.fst '' S (T n)) := ⟨z.1,mem_image_of_mem _ hz⟩
  have e : f x = P := attached_eq_of_grid g one (att x) hp on
  rw [← e]
  exact (sp ⟨z,hz⟩).2

/-- A finite collection of requested levels can be met by one continuum
of actual frames. No restriction is placed on six-secant lines. -/
theorem finite_visit (no : ¬ HasTrefoilHexagon K) (reach : Reaches K w lo hi S)
    (eqs : TestEquations K hw hs lo hi S C) (hT : ∀ n, T n ∈ levelsIn lo hi)
    (ctrl : GridControl K hw hs T C)
    (sel : ∀ z ∈ S (T 0), Selected K hw hs z.1) (s : Finset ℕ) :
    ∃ P ∈ Support.planes K, ∃ V ⊆ Visited K w lo hi S ∩ InPlane P, IsConnected V ∧
      (V ∩ TestFrames K w S (T 0)).Nonempty ∧
      ∀ n ∈ s, (V ∩ TestFrames K w S (T n)).Nonempty := by
  obtain ⟨G,cg,lg,base,visit,grid⟩ := grid_path T hT s
  obtain ⟨U,cu,conn,full,on⟩ := reach G cg lg
  let V := Prod.snd '' U
  have cv : IsCompact V := cu.image continuous_snd
  have con : IsConnected V := conn.image _ continuous_snd.continuousOn
  have hit (l : PairLevel) (hl : l ∈ range G) : (V ∩ TestFrames K w S l).Nonempty := by
    obtain ⟨u,rfl⟩ := hl
    obtain ⟨y,hy,rfl⟩ := full u
    obtain ⟨z,hz,e⟩ := on y hy
    exact ⟨y.2,mem_image_of_mem _ hy,z.1,mem_image_of_mem _ hz,e⟩
  have sub : V ⊆ Visited K w lo hi S := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,lg y.1,on y hy⟩
  have anchor : ∃ v ∈ V, v ∈ Covered K := by
    obtain ⟨v,hv,x,⟨z,hz,rfl⟩,rfl⟩ := hit _ base
    refine ⟨_,hv,covered_iff.mpr ?_⟩
    obtain ⟨_,fit,_⟩ := eqs _ (hT 0) z hz
    by_cases cf : CollinearFrame K hw hs z.1
    · have h := sel z hz
      exact flat_listed h.1 cf (h.2.1 (fit_completed fit (eqs _ (hT 0) z hz).2.2 cf))
    exact listed_of_fit (x := z.1) (a := z.2.1) (b := z.2.2.1) no fit cf
  obtain ⟨D,count,thin,control⟩ := ctrl
  have casesV : ∀ v ∈ V, ∃ x : FrameBase τ, vertices K w x = v ∧ GoodRear K hw hs x ∧
      (¬ CollinearFrame K hw hs x → v ∈ Covered K) ∧
      (CollinearFrame K hw hs x → Completed K hw hs x ∧ AtMostOne K v ∧
        (v ∉ Covered K → v ∈ ⋃₀ D)) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,e⟩ := on y hy
    obtain ⟨eq,fit,ahead⟩ := eqs _ (lg y.1) z hz
    obtain ⟨n,i,hi⟩ := grid y.1
    obtain ⟨g,one⟩ := control n i z.1 ((eq i).trans hi)
    refine ⟨z.1,e,g,?_,?_⟩
    · intro off
      rw [← e]
      exact covered_iff.mpr (listed_of_fit (x := z.1) (a := z.2.1) (b := z.2.2.1) no fit off)
    intro cf
    have co := fit_completed fit ahead cf
    exact ⟨co.completed,e ▸ one co cf⟩
  have cover : V \ Covered K ⊆ ⋃₀ D := by
    rintro v ⟨hv,bad⟩
    obtain ⟨x,_,_,noncol,line⟩ := casesV v hv
    exact (line (Classical.byContradiction (fun h => bad (noncol h)))).2.2 bad
  obtain ⟨P,p,inc⟩ := across_grid_frames (τ := τ) (hw := hw) (hs := hs) cv con anchor
    (by
      intro v hv
      obtain ⟨x,e,g,a,b⟩ := casesV v hv
      exact ⟨x,e,g,a,fun cf => ⟨(b cf).1,(b cf).2.1⟩⟩) D count thin cover
  exact ⟨P,p,V,fun v hv => ⟨sub hv,inc v hv⟩,con,hit _ base,
    fun n hn => hit _ (visit n hn)⟩

end
end Tame.Ray.Box
