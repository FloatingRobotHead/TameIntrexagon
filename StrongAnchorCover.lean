module

public import StrongAnchor

@[expose] public section

/-!
# A finite family of tests forces membership in prescribed open boxes

Append the closed complement of the boxes to the sequence of targets.
If every finite family can meet it as well as the winners, compactness
gives a single connected set meeting the complement and all the winners.
The pinned intervals of that set would then escape their own cover.
-/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}

private theorem marked_span {D : ConeTest K} (h : Marked D)
    {P : Set Space} (hp : P ∈ Support.planes K)
    {v : FourPoints} (hv : v ∈ D.B) (on : v ∈ InPlane P) : SpannedByArcs K P := by
  obtain ⟨f,_,_,att,sp,_⟩ := h.reg.lab
  obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := hv
  have carries : Carries K D.w z.1 P := by unfold Carries; rw [e]; exact on
  let x : ↥(Prod.fst '' D.S) := ⟨z.1,mem_image_of_mem _ hz⟩
  have g := h.reg.good z hz
  have fe : f x = P := attached_eq_of_grid g (h.one z hz) (att x) hp carries
  obtain ⟨onZ,sparse⟩ := sp ⟨z,hz⟩
  rw [← fe]
  exact (att x).spanned g (h.reg.real z hz).fit onZ sparse

/-- Pin the two section intervals of a given connected simultaneous witness. -/
theorem Series.pin_witness (series : Series T R) (tiny : ArbitrarilySmall T)
    (A : ∀ n, (R n).Planes) {P : Set Space} (hp : P ∈ Support.planes K)
    {B : Set FourPoints} (sub : B ⊆ InSection K P) (conn : IsConnected B)
    (hit : ∀ n, (B ∩ (R n).winners (A n)).Nonempty) :
    ∃ I J b, PinnedCone T R P I J b ∧ B ⊆ labelFrames (P,I,J) := by
  obtain ⟨a,ha⟩ := conn.nonempty
  let V := connectedComponentIn (InSection K P) a
  have bv : B ⊆ V := conn.2.subset_connectedComponentIn ha sub
  have hv : IsConnected V := isConnected_connectedComponentIn_iff.mpr (sub ha)
  have base (n) : ∃ b : (R n).B, b.val ∈ B ∧ (R n).Works ((R n).accepts (A n)) b := by
    obtain ⟨_,hb,b,works,rfl⟩ := hit n
    exact ⟨b,hb,works⟩
  choose b inside works using base
  have span := marked_span (series.marked 0) hp (b 0).property (fun j => (sub (inside 0) j).2)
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
  refine ⟨I,J,b,⟨hp,span,hi,hj,?_,fun n v h => ends _ (contain n v h),
    ε,pos,fun n low z hz => arcs n low z (contain n _ hz)⟩,fun _ h => ends _ (bv h)⟩
  intro n eq
  obtain ⟨_,univ⟩ := (comp n).1
  exact (R n).change_equation univ eq

theorem Series.finite_cover (series : Series T R) (tiny : ArbitrarilySmall T)
    (A : ∀ n, (R n).Planes) (m : ℕ) {U : Set FourPoints} (op : IsOpen U)
    (covered : ∀ P I J b, PinnedCone T R P I J b → labelFrames (P,I,J) ⊆ U) :
    ∃ s : Finset ℕ, 0 ∈ s ∧ m ∈ s ∧
      ∀ P ∈ Support.planes K, ∀ C ⊆ InSection K P, IsConnected C →
        (∀ n ∈ s, (C ∩ (R n).winners (A n)).Nonempty) → C ⊆ U := by
  classical
  obtain ⟨L,fin,list,anchor⟩ := (series.marked 0).strongPlanes
  let F : ℕ → Set FourPoints
    | 0 => Uᶜ
    | n+1 => (R n).winners (A n)
  have closed : ∀ n, IsClosed (F n)
    | 0 => op.isClosed_compl
    | n+1 => (R n).winners_closed (series.marked n).reg _
  by_contra bad
  have finite (s : Finset ℕ) :
      ∃ P ∈ L, ∃ C ⊆ InSection K P, IsConnected C ∧ (C ∩ F 0).Nonempty ∧
        ∀ n ∈ s, (C ∩ F n).Nonempty := by
    let t := insert 0 (insert m (s.image Nat.pred))
    have zero : 0 ∈ t := Finset.mem_insert_self _ _
    have force : m ∈ t := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have miss : ¬ ∀ P ∈ Support.planes K, ∀ C ⊆ InSection K P, IsConnected C →
        (∀ n ∈ t, (C ∩ (R n).winners (A n)).Nonempty) → C ⊆ U :=
      fun h => bad ⟨t,zero,force,h⟩
    push Not at miss
    obtain ⟨P,hp,C,sub,conn,visits,escape⟩ := miss
    obtain ⟨v,hv,win⟩ := visits 0 zero
    have pl := anchor P hp v ((R 0).winners_sub _ win) (fun j => (sub hv j).2)
    have start : (C ∩ F 0).Nonempty := not_subset.mp escape
    refine ⟨P,pl,C,sub,conn,start,?_⟩
    rintro (_|n) hn
    · exact start
    exact visits n (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨n+1,hn,rfl⟩)))
  obtain ⟨P,hp,B,sub,_,conn,hit⟩ := Continuation.finite_components fin (InSection K)
    (fun _ h => section_compact (list h)) F closed finite
  obtain ⟨I,J,b,pin,inc⟩ := series.pin_witness tiny A (list hp) sub conn (fun n => hit (n+1))
  obtain ⟨v,hv,miss⟩ := hit 0
  exact miss (covered P I J b pin (inc hv))

end
end Tame.Ray.Box
