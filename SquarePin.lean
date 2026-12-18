module

public import PlaneSpan
public import FinitePath
public import LineCollapse
public import Reach

@[expose] public section

/-! Pinning on a whole square of levels. It suffices that the test
at a single chosen pair admits finitely many planes. The path and the
connected family may depend on the finite set of tests. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w lo hi : ℝ} {hw : 0 < w} {hs : w < 1/2}

abbrev PairLevel := Bool → ℝ
def levelsIn (lo hi : ℝ) : Set PairLevel := {q | ∀ i, q i ∈ Icc lo hi}

def Reaches (K : Knot) (w lo hi : ℝ) (S : PairLevel → Set (TestPoint τ)) : Prop :=
  ∀ L : Time → PairLevel, Continuous L → (∀ u i, L u i ∈ Icc lo hi) →
    ∃ U : Set StageFrame, IsCompact U ∧ IsConnected U ∧
      (∀ u : Time, ∃ y ∈ U, y.1 = u) ∧
      ∀ y ∈ U, ∃ z ∈ S (L y.1), vertices K w z.1 = y.2

def LineTest (K : Knot) (hw : 0 < w) (hs : w < 1/2) (lo hi : ℝ)
    (S : PairLevel → Set (TestPoint τ)) : Prop :=
  ∃ l ∈ levelsIn lo hi, ∃ z ∈ S l, OnLine K (timesOf hw hs z)

def PlaneTest (K : Knot) (hw : 0 < w) (hs : w < 1/2) (lo hi : ℝ)
    (S : PairLevel → Set (TestPoint τ)) : Prop :=
  ∃ P ∈ Support.planes K, SpannedByArcs K P ∧
    ∀ l ∈ levelsIn lo hi, ∃ z ∈ S l, ∀ i, K.curve (timesOf hw hs z i) ∈ P

private theorem listedPlane {P : Set Space} (hp : P ∈ Support.planes K) : IsPlane P := by
  obtain ⟨H,d,s,n,rfl,hn,_⟩ := hp
  refine ⟨H.toLinearMap,d,?_,rfl⟩
  intro h
  have m : H.toLinearMap n = 1 := hn
  simp [h] at m

private theorem all_six_in {z : TestPoint τ} (fit : HasFit K (timesOf hw hs z))
    {P : Set Space} (hp : IsPlane P) (h : Carries K w z.1 P) :
    ∀ i, K.curve (timesOf hw hs z i) ∈ P := by
  obtain ⟨p,u,v,X,Y,fit⟩ := fit
  obtain ⟨H,d,_,rfl⟩ := hp
  have e (j : Fin 4) : H (vertices K w z.1 j) = d := h j
  intro i
  fin_cases i
  · exact e 0
  · exact e 1
  · change H (K.curve (timesOf hw hs z 2)) = _
    rw [← fit.red]
    exact frameMap_plane _ _ _ _ _ (e 0) (e 1) (e 2) (e 3) X
  · exact e 2
  · exact e 3
  · change H (K.curve (timesOf hw hs z 5)) = _
    rw [← fit.blue]
    exact frameMap_plane _ _ _ _ _ (e 0) (e 1) (e 2) (e 3) Y

private theorem from_finite {D : Set (Set Space)} (fin : D.Finite)
    {hit : Set Space → PairLevel → Prop} {ok : Set Space → Prop}
    (h : ∀ A : Set PairLevel, A.Finite → A ⊆ levelsIn lo hi →
      ∃ P ∈ D, ok P ∧ ∀ l ∈ A, hit P l) :
    ∃ P ∈ D, ok P ∧ ∀ l ∈ levelsIn lo hi, hit P l := by
  classical
  by_contra no
  let E := {P : Set Space | P ∈ D ∧ ok P}
  have fE : E.Finite := fin.subset (fun _ hp => hp.1)
  have bad (P : E) : ∃ l ∈ levelsIn lo hi, ¬ hit P.val l := by
    by_contra! all
    exact no ⟨_,P.property.1,P.property.2,all⟩
  choose miss mem wrong using bad
  letI : Fintype E := fE.fintype
  obtain ⟨P,hp,good,all⟩ := h (range miss) (finite_range miss) (range_subset_iff.mpr mem)
  let q : E := ⟨P,hp,good⟩
  exact wrong q (all _ (mem_range_self q))

set_option maxHeartbeats 800000 in
theorem square_pin {S : PairLevel → Set (TestPoint τ)} (no : ¬ HasTrefoilHexagon K)
    (reach : Reaches K w lo hi S)
    (fit : ∀ l ∈ levelsIn lo hi, ∀ z ∈ S l, HasFit K (timesOf hw hs z))
    {q : PairLevel} (hq : q ∈ levelsIn lo hi) (label : Labelled K hw hs (S q))
    (good : ∀ z ∈ S q, GoodRear K hw hs z.1) :
    LineTest K hw hs lo hi S ∨ PlaneTest K hw hs lo hi S := by
  apply or_iff_not_imp_left.mpr
  intro free
  obtain ⟨f,_,fin,att,sp,_⟩ := label
  let hit (P : Set Space) (l : PairLevel) := ∃ z ∈ S l, ∀ i, K.curve (timesOf hw hs z i) ∈ P
  let ok (P : Set Space) := P ∈ Support.planes K ∧ SpannedByArcs K P
  suffices ∃ P ∈ range f, ok P ∧ ∀ l ∈ levelsIn lo hi, hit P l by
    obtain ⟨P,_,⟨hp,span⟩,all⟩ := this
    exact ⟨P,hp,span,all⟩
  apply from_finite fin
  intro A fa sub
  have le := (hq false).1.trans (hq false).2
  obtain ⟨L,cl,lv,visit⟩ := box_path le (insert q A) (fa.insert q)
    (fun _ h => (mem_insert_iff.mp h).elim (fun e => e.symm ▸ hq) (fun e => sub e))
  obtain ⟨U,cu,conn,full,on⟩ := reach L cl lv
  have hits (y) (_hy : y ∈ U) := fit (L y.1) (lv y.1)
  have fits : ∀ y ∈ U, ∃ (x : FrameBase τ) (a b : Time),
      vertices K w x = y.2 ∧ HasFit K (orderedTimes hw hs x a b) := by
    intro y hy
    obtain ⟨z,hz,eq⟩ := on y hy
    exact ⟨_,_,_,eq,hits y hy z hz⟩
  rcases across_planes cu conn no fits with ⟨y,hy,x,eq,line⟩|⟨P,hp,planes⟩
  · obtain ⟨z,hz,e⟩ := on y hy
    exact (free ⟨_,lv y.1,z,hz,collapsed_fit (eq.trans e.symm) line (hits y hy z hz)⟩).elim
  have each (l) (hl : l ∈ insert q A) : ∃ z ∈ S l, Carries K w z.1 P := by
    obtain ⟨u,rfl⟩ := visit hl
    obtain ⟨y,hy,rfl⟩ := full u
    obtain ⟨z,hz,e⟩ := on y hy
    refine ⟨z,hz,?_⟩
    unfold Carries
    rw [e]
    exact planes y hy
  obtain ⟨z,hz,hpZ⟩ := each q (mem_insert _ _)
  have off : ¬ CollinearFrame K hw hs z.1 := fun line =>
    free ⟨_,hq,z,hz,collapsed_fit rfl line (fit q hq z hz)⟩
  let x : ↥(Prod.fst '' S q) := ⟨z.1,mem_image_of_mem _ hz⟩
  have ap : Attached K hw hs z.1 P := ⟨listedPlane hp,hpZ,fun e => (off e).elim⟩
  have eq : f x = P := (att x).unique ap (good z hz)
  have spans : SpannedByArcs K P := by
    obtain ⟨_,_,_,_,_,fz⟩ := fit q hq z hz
    obtain ⟨allz,sz⟩ := sp ⟨z,hz⟩
    rw [← eq]
    exact (att x).spanned (good z hz) fz allz sz
  refine ⟨P,⟨x,eq⟩,⟨hp,spans⟩,?_⟩
  intro l hl
  obtain ⟨z,hz,hh⟩ := each l (mem_insert_of_mem _ hl)
  exact ⟨z,hz,all_six_in (fit l (sub hl) z hz) (listedPlane hp) hh⟩

end
end Tame.Ray.Box
