module

public import ConeSeries
public import ConeArc
public import ConeSection
public import JointPin
public import ReorientCone

@[expose] public section

/-! One supporting plane and two section intervals for the entire
sequence of universal components, with a common height convention. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section

structure PinnedCone {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K)
    (P I J : Set Space) (b : ∀ n, (R n).B) : Prop where
  listed : P ∈ Support.planes K
  span : SpannedByArcs K P
  left : SectionInterval K P I
  right : SectionInterval K P J
  universal : ∀ n, ∀ A : PlaneEquation P, (R n).Universal (b n) P A
  ends : ∀ n, ∀ v ∈ connectedComponent (b n),
    v.val 0 ∈ I ∧ v.val 1 ∈ I ∧ v.val 2 ∈ J ∧ v.val 3 ∈ J
  arcs : ∃ ε : ℝ, 0 < ε ∧ ∀ n, (∀ i, T n i < ε) →
    ∀ z : (R n).S, (R n).base z ∈ connectedComponent (b n) →
      WithinIntervals K (R n).w z.val.1 I J

theorem Series.pinned {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}
    (series : Series T R) (no : ¬ HasTrefoilHexagon K) (tiny : ArbitrarilySmall T) :
    ∃ (P I J : Set Space) (b : ∀ n, (R n).B), PinnedCone T R P I J b := by
  classical
  let A (n : ℕ) := Classical.choice ((R n).planes_exist (series.marked n).reg no)
  obtain ⟨P,hp,span,B,sub,_,conn,hit⟩ := series.pin no A
  obtain ⟨a,ha⟩ := conn.nonempty
  let V := connectedComponentIn (InSection K P) a
  have bv : B ⊆ V := conn.2.subset_connectedComponentIn ha sub
  have hv : IsConnected V := isConnected_connectedComponentIn_iff.mpr (sub ha)
  have base (n) : ∃ b : (R n).B, b.val ∈ B ∧ (R n).Works ((R n).accepts (A n)) b := by
    obtain ⟨_,hb,b,works,rfl⟩ := hit n
    exact ⟨b,hb,works⟩
  choose b inside works using base
  have comp (n) := (R n).universal_in_plane (series.marked n) (A n) hp (sub (inside n)) (works n)
  have contain (n) : ∀ v ∈ connectedComponent (b n), v.val ∈ V := by
    let C := Subtype.val '' connectedComponent (b n)
    have pc : IsPreconnected C :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have on : C ⊆ InSection K P := by
      rintro _ ⟨x,hx,rfl⟩
      exact (comp n).2 x hx
    have start : (b n).val ∈ C := mem_image_of_mem _ mem_connectedComponent
    intro v hv'
    unfold V
    rw [connectedComponentIn_eq (bv (inside n))]
    exact pc.subset_connectedComponentIn start on (mem_image_of_mem _ hv')
  obtain ⟨I,J,hi,hj,ends,ε,pos,arcs⟩ :=
    series.sections tiny hp (connectedComponentIn_subset _ _) hv
      (fun n => ⟨(b n).val,bv (inside n),(b n).property⟩)
  refine ⟨P,I,J,b,hp,span,hi,hj,?_,fun n v hv => ends _ (contain n v hv),
    ε,pos,fun n low z hz => arcs n low z (contain n _ hz)⟩
  intro n eq
  obtain ⟨_,univ⟩ := (comp n).1
  exact (R n).change_equation univ eq

/-- The level list and every error budget are set before the
components. No positive lower bound on either level is required. -/
def UniversalScales (K : Knot) : Prop :=
  ∃ H a : ℝ, 0 < H ∧ H < 3/4 ∧ 0 < a ∧
    ∀ T : ℕ → PairLevel, Function.Injective T → (∀ n i, T n i ∈ Ioc 0 H) →
      ArbitrarilySmall T → ∀ q : ℕ → Shape, (∀ n, (q n).Safe a) →
      ∀ budget : ℕ → ℝ, (∀ n, 0 < budget n) →
      ∀ L : Set (Set Space), L.Countable →
      ∃ (R : ℕ → ConeTest K) (P I J : Set Space) (b : ∀ n, (R n).B),
        Controlled T R budget L ∧ PinnedCone T R P I J b ∧
        ∀ n, (R n).p = (q n).p ∧ (R n).μ = (q n).μ ∧ (R n).κ = (q n).κ

theorem universal_scales {K : Knot} (hits : ManyHits K (Option Bool))
    (no : ¬ HasTrefoilHexagon K) : UniversalScales K := by
  obtain ⟨H,a,pos,small,ha,go⟩ := cone_series hits no (no_openPairs_continuous no)
  refine ⟨H,a,pos,small,ha,?_⟩
  intro T inj inside tiny q safe budget bp L count
  obtain ⟨R,control,model⟩ := go T inj inside tiny q safe budget bp L count
  obtain ⟨P,I,J,b,pin⟩ := control.toSeries.pinned no tiny
  exact ⟨R,P,I,J,b,control,pin,model⟩

end
end Tame.Ray.Box
