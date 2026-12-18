module

public import ConeFields
public import ConeCompact

@[expose] public section

/-! Universality with independent station arguments on the entire
closed station interval of the knot. -/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

def winners (A : D.Planes) : Set FourPoints :=
  Subtype.val '' {b : D.B | D.Works (D.accepts A) b}

theorem winners_closed (reg : D.Regular) (A : D.Planes) : IsClosed (D.winners A) :=
  ((D.works_compact _ (D.accepts_closed reg A)).image continuous_subtype_val).isClosed

theorem winners_sub (A : D.Planes) : D.winners A ⊆ D.B :=
  by rintro _ ⟨x,_,rfl⟩; exact x.property

theorem winners_nonempty (reg : D.Regular) (A : D.Planes) : (D.winners A).Nonempty := by
  obtain ⟨z,_⟩ := D.force_field reg A (fun _ _ => 0) (fun _ => continuous_const)
  obtain ⟨b,hb⟩ := D.component_of_fields ⟨_,z.property⟩ _ (D.accepts_closed reg A)
    (D.force_field reg A)
  exact ⟨_,b,hb,rfl⟩

abbrev Station (K : Knot) := ↥(Icc (0 : ℝ) (lastStation K))

def stationOf (i : Bool) (z : D.S) : Station K :=
  ⟨D.value i z.val,by
    obtain ⟨_,_,_,r,s,_⟩ := z.property
    cases i
    · exact r
    · exact s⟩

/-- The component, supporting plane and equation are fixed before
either continuous station field is chosen. All records over the
component lie in the plane and obey the two-active-points bound. -/
def Universal (b : D.B) (P : Set Space) (A : PlaneEquation P) : Prop :=
  (∀ z : D.S, D.base z ∈ connectedComponent b →
    (∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P) ∧
    SparseSix K (timesOf D.hw D.hs z.val) P) ∧
  ∀ g : Bool → ↥(connectedComponent b) × Station K → ℝ, (∀ i, Continuous (g i)) →
    ∃ z : D.S, ∃ hb : D.base z ∈ connectedComponent b,
      D.cone A.H A.d z.val (g false (⟨D.base z,hb⟩,D.stationOf false z),
                            g true (⟨D.base z,hb⟩,D.stationOf true z))

theorem universal_of_works (A : D.Planes) {b : D.B} (works : D.Works (D.accepts A) b) :
    D.Universal b (A.P b) (A.eqn b) := by
  constructor
  · intro z hz
    rw [← D.lc_component A.lc hz]
    exact ⟨A.on z,A.sparse z⟩
  intro g cg
  have pos : 0 ≤ lastStation K := by
    unfold lastStation
    linarith [Metric.diam_nonneg (s := range K.curve)]
  let clamp : ℝ → Station K := projIcc _ _ pos
  have fix (z : D.S) (i : Bool) : clamp (D.value i z.val) = D.stationOf i z :=
    projIcc_of_mem pos (D.stationOf i z).property
  obtain ⟨z,hz,e⟩ := works (fun i x => g i (x.1,clamp x.2))
    (fun i => (cg i).comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
  refine ⟨z,hz,?_⟩
  unfold accepts at e
  rw [D.lc_component A.hc hz,D.lc_component A.dc hz,fix,fix] at e
  exact e

theorem universal_component (reg : D.Regular) (no : ¬ HasTrefoilHexagon K) :
    ∃ b : D.B, ∃ P ∈ Support.planes K, ∃ A : PlaneEquation P, D.Universal b P A := by
  obtain ⟨A⟩ := D.planes_exist reg no
  obtain ⟨_,b,hb,rfl⟩ := D.winners_nonempty reg A
  exact ⟨b,_,A.planes b,A.eqn b,D.universal_of_works A hb⟩

end
end Tame.Ray.Box.ConeTest
