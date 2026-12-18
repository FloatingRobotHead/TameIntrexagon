module

public import StrongSeries
public import StrongUnremoved
public import OpposingFinish

@[expose] public section

/-!
# A surviving label with prescribed opposing endpoint signs

Choose the correcting test before fixing any of the universal
components. Only the finitely many labels at the reference test need
to be considered. If the knot has no trefoil hexagon, the surviving
label is a single interval admitting the two opposite endpoint signs.
-/
namespace Tame.Ray.Box
open Set Split ScaleArray
variable {K : Knot}

def OpposingSection (D : ConeTest K) (P I : Set Space) (E : PlaneEquation P) : Prop :=
  P ∈ Support.planes K ∧ SectionInterval K P I ∧
    ArmEnd K E.H E.d I false ∧ ArmEnd K (-E.H) (-E.d) I true ∧
    ∀ z : D.S, (D.base z).val ∈ labelFrames (P,I,I) →
      WithinIntervals K D.w z.val.1 I I ∧
      (∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P) ∧
      SparseSix K (timesOf D.hw D.hs z.val) P

set_option maxHeartbeats 1000000 in
theorem opposing_survives (hits : UniformManyHits K) (no : ¬ HasTrefoilHexagon K) :
    ∃ (D : ConeTest K) (P I : Set Space) (E : PlaneEquation P), Marked D ∧
      (∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u)) ∧
      OpposingSection D P I E ∧ ¬ D.Removable (P,I,I) := by
  obtain ⟨H,a,pos,small,ha,go⟩ :=
    fixed_series_spaced (hits.hits (Option Bool)) no (no_openPairs_continuous no)
  obtain ⟨q,p,μ,κ,safe,params,p0,μ0,ks,ms,ratios⟩ := triple_shapes_spaced ha
  obtain ⟨R,c,adj,periodic,spacing,model⟩ :=
    go (tripleLevels H) (array_injective pos) (array_inside pos) (array_tiny pos)
      q safe (fun i => tripleLevels H i false) (fun i => (array_inside pos i false).1)
      (FlatLimit.exclusions K) (FlatLimit.countable_exclusions K)
  obtain ⟨j,arcs⟩ := c.toSeries.uniform_arcs (array_tiny pos)
  obtain ⟨P,I,J,b,pin,keep⟩ := c.toSeries.surviving_label (array_tiny pos) adj no j
  have bounds (m n : ℕ) : 0 < p m ∧ p m < 1/2 ∧ 0 < μ m n ∧ 2*μ m n < p m ∧
      0 < κ m n ∧ κ m n ≤ (μ m n)^2 ∧ μ m n ≤ (p m)^2 := by
    obtain ⟨hp,hm,hk⟩ := params m n 0
    have ok := safe (cell m n 0)
    unfold Shape.Safe at ok
    rw [hp,hm,hk] at ok
    exact ⟨ok.1.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1.1,ks m n,ms m n⟩
  let A : ScaleArray K (FlatLimit.exclusions K) :=
    ⟨H,pos,small,R,P,I,J,b,c,pin,p,μ,κ,fun m n k => by
      obtain ⟨hp,hm,hk⟩ := model (cell m n k)
      obtain ⟨ep,em,ek⟩ := params m n k
      exact ⟨hp.trans ep,hm.trans em,(congrArg Subtype.val hk).trans ek⟩,
      bounds,p0,μ0,fun m n _ he => c.short_front m n he,
      pin.trim c pos,pin.signs c.toSeries⟩
  have seam : A.Seamed := fun m n k => periodic (cell m n k)
  have splice : A.Spliced := spliced_of_spacing seam (fun m n k => (spacing (cell m n k)).1)
  have swept : Swept A := ScaleArray.swept seam splice
    (fun m n k => (spacing (cell m n k)).2) ratios hits no
  have same : A.I = A.J := swept.same no (Set.Subset.refl _)
  obtain ⟨F,ini,term,_⟩ := Common.opposing_of_failure same no
  have eq : I = J := same
  rw [← eq] at keep
  have label : (P,I,I) ∈ strongLabels (R 0) := by
    have h := pin.strongLabel 0
    rwa [← eq] at h
  exact ⟨R j,P,I,F,c.marked j,periodic j,⟨pin.listed,pin.left,ini,term,arcs _ _ label⟩,keep⟩

end Tame.Ray.Box
