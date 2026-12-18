module

public import StarGraph
public import WeakSakuma

/-!
# Towers on graphs over truncated closed stars

The original disk map need not be PL. Two ordered pairs of patches
disappear at each ascent, while every diagonal pair survives. This
gives the bound n.choose 2 for the length of the ascent.
-/
@[expose] public section
namespace WeakSakuma.Tower
open Set Function Topology
noncomputable section

variable {D : Type} [TopologicalSpace D] {O A B : Stage D} {n m : ℕ}
  {U : Fin n → Set D}

/-- A lost identification between two source patches loses both orders.
A point on the diagonal rules out the possibility that the two
witnesses belonged to the same patch. -/
theorem Tracks.drop_pair [CompactSpace D] (tr : Tracks (coincidences O U) A)
    (conn : ∀ k, IsPreconnected (coincidences O U k)) (u : Ascent A B) :
    (alive (coincidences O U) B).card + 2 ≤ (alive (coincidences O U) A).card := by
  let P := coincidences O U
  let b := alive P B
  have sub : b ⊆ alive P A := by
    intro i hi
    obtain ⟨p,hp,eq⟩ := mem_alive.mp hi
    exact mem_alive.mpr ⟨p,hp,u.down eq⟩
  obtain ⟨x,y,h,lost⟩ := u.loss
  obtain ⟨⟨i,j⟩,pair⟩ := tr.covers x y h
  have rev : (y,x) ∈ P (j,i) := ⟨pair.2.1,pair.1,pair.2.2.symm⟩
  have absent : (i,j) ∉ b :=
    fun hs => lost ((tr.up conn u).whole (i,j) (mem_alive.mp hs) (x,y) pair)
  have absent' : (j,i) ∉ b :=
    fun hs => lost ((tr.up conn u).whole (j,i) (mem_alive.mp hs) (y,x) rev).symm
  have ne : i ≠ j := by
    rintro rfl
    exact absent (mem_alive.mpr ⟨(x,x),⟨pair.1,pair.1,rfl⟩,rfl⟩)
  have ab2 : (i,j) ∉ insert (j,i) b := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with eq|mem
    · exact ne (congrArg Prod.fst eq)
    exact absent mem
  have sub2 : insert (i,j) (insert (j,i) b) ⊆ alive P A :=
    Finset.insert_subset (mem_alive.mpr ⟨(x,y),pair,h⟩)
      (Finset.insert_subset (mem_alive.mpr ⟨(y,x),rev,h.symm⟩) sub)
  have le := Finset.card_le_card sub2
  rw [Finset.card_insert_of_notMem ab2, Finset.card_insert_of_notMem absent'] at le
  exact le

theorem Chain.count_both [CompactSpace D] {R : Stage D → Stage D → Prop}
    (chain : Chain R A B m)
    (step : ∀ S T, R S T → Nonempty (Ascent S T))
    (conn : ∀ i, IsPreconnected (coincidences O U i))
    (tr : Tracks (coincidences O U) A) :
    2*m + (alive (coincidences O U) B).card ≤ (alive (coincidences O U) A).card := by
  induction chain with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨u⟩ := step _ _ h
    have dec := tr.drop_pair conn u
    have rest := ih (tr.up conn u)
    omega

theorem Chain.length_choose [CompactSpace D] {R : Stage D → Stage D → Prop}
    (chain : Chain R A B m)
    (step : ∀ S T, R S T → Nonempty (Ascent S T))
    (cover : ∀ x, ∃ i, x ∈ U i)
    (ne : ∀ i, (U i).Nonempty)
    (conn : ∀ k, IsPreconnected (coincidences A U k)) :
    m ≤ n.choose 2 := by
  let P := coincidences A U
  have upper : (alive P A).card ≤ n*n := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using (alive P A).card_le_univ
  let Δ (i : Fin n) := (i,i)
  have inj : Injective Δ := fun _ _ e => congrArg Prod.fst e
  have lower : n ≤ (alive P B).card := by
    have sub : Finset.univ.image Δ ⊆ alive P B := by
      intro k hk
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨x,hx⟩ := ne i
      exact mem_alive.mpr ⟨(x,x),⟨hx,hx,rfl⟩,rfl⟩
    simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
      using Finset.card_le_card sub
  have bound : 2*m + (alive P B).card ≤ n*n :=
    (chain.count_both step conn (tracks_initial A U cover)).trans upper
  rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2),
    Nat.mul_sub,mul_one]
  omega

/-- Termination on compact images from preconnected coincidences. -/
theorem last_patches [CompactSpace D] [ContractibleSpace D] (O : Stage D)
    (U : Fin n → Set D) (cover : ∀ x, ∃ i, x ∈ U i) (ne : ∀ i, (U i).Nonempty)
    (conn : ∀ k, IsPreconnected (coincidences (imageStage O) U k)) :
    ∃ (B : Stage D) (m : ℕ), Chain (Move Full (fun _ p => p.Two)) (imageStage O) B m ∧
      Full B ∧ m ≤ n.choose 2 ∧ TerminalImage B := by
  have step : ∀ S T : Stage D, Move Full (fun _ p => p.Two) S T → Nonempty (Ascent S T) := by
    rintro S T ⟨hS,_,p,_,j,cj,inj,he⟩
    exact ⟨{
      E := p.E
      q := p.q
      cover := p.cov
      j := j
      cj := cj
      inj := inj
      lift := he
      obstruction := no_section_deforms hS.deforms p }⟩
  obtain ⟨B,m,t,stop,_⟩ := terminal_tower _ _ cover conn step
  have full := t.good (imageStage_full O)
  refine ⟨B,m,t,full,t.length_choose step cover ne conn,terminal_image ?_⟩
  intro p hp
  obtain ⟨g,cg,hg⟩ := lift_disk B p
  obtain ⟨C,gC,j,cj,inj,eq⟩ := trim_image B p g cg hg
  apply stop C
  exact ⟨full,gC,p,hp,j,cj,inj,fun x => (congrArg p.q (congrFun eq x)).trans (hg x)⟩

end
end WeakSakuma.Tower

namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)

/-- The part of the thick graph assigned to a given source patch. -/
def cell (i : Fin n) : Set ↥L.block := Subtype.val ⁻¹' (L.S i ×ˢ L.patch i)

theorem cell_cover (x : L.block) : ∃ i, x ∈ L.cell i :=
  by obtain ⟨i,hi⟩ := mem_iUnion.mp x.property; exact ⟨i,hi⟩

theorem cell_nonempty (i) : (L.cell i).Nonempty := by
  obtain ⟨w,hw⟩ := L.nonempty i
  let z : StandardDisk := ⟨w,L.small i hw⟩
  exact ⟨L.graph z,hw,(L.inside z i hw).le⟩

theorem cell_compact (i) : IsCompact (L.cell i) := by
  letI : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  exact (((L.compactS i).prod (L.compactPatch i)).isClosed.preimage continuous_subtype_val).isCompact

theorem cell_target (i) : L.stage.f '' L.cell i = L.patch i := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  obtain ⟨w,hw⟩ := L.nonempty i
  intro hy
  exact ⟨⟨(w,y),mem_iUnion.mpr ⟨i,hw,hy⟩⟩,⟨hw,hy⟩,rfl⟩

theorem cell_coincidences (hc : ∀ i j, IsPreconnected (L.patch i ∩ L.patch j))
    (k : Fin n × Fin n) :
    IsPreconnected (coincidences (imageStage L.stage) L.cell k) := by
  obtain ⟨i,j⟩ := k
  let W := (L.S i ×ˢ L.S j) ×ˢ (L.patch i ∩ L.patch j)
  letI : PreconnectedSpace ↥W := isPreconnected_iff_preconnectedSpace.mp
    (((L.convexS i).isPreconnected.prod (L.convexS j).isPreconnected).prod (hc i j))
  let b (p : W) : ↥L.block × ↥L.block :=
    (⟨(p.val.1.1,p.val.2),mem_iUnion.mpr ⟨i,p.property.1.1,p.property.2.1⟩⟩,
     ⟨(p.val.1.2,p.val.2),mem_iUnion.mpr ⟨j,p.property.1.2,p.property.2.2⟩⟩)
  have cb : Continuous b :=
    ((continuous_subtype_val.fst.fst.prodMk continuous_subtype_val.snd).subtype_mk _).prodMk
      ((continuous_subtype_val.fst.snd.prodMk continuous_subtype_val.snd).subtype_mk _)
  have eq : coincidences (imageStage L.stage) L.cell (i,j) = range b := by
    ext p
    obtain ⟨⟨⟨x,y⟩,hxy⟩,⟨⟨z,v⟩,hzv⟩⟩ := p
    constructor
    · rintro ⟨hx,hz,eq⟩
      have same : y = v := congrArg Subtype.val eq
      subst v
      exact ⟨⟨((x,z),y),⟨hx.1,hz.1⟩,hx.2,hz.2⟩,rfl⟩
    · rintro ⟨q,hq⟩
      rw [← hq]
      exact ⟨⟨q.property.1.1,q.property.2.1⟩,⟨q.property.1.2,q.property.2.2⟩,rfl⟩
  rw [eq]
  exact isPreconnected_range cb

variable {B : Stage ↥L.block}

def piece (B : Stage ↥L.block) (i : Fin n) : Set B.X := B.f '' L.cell i

theorem piece_compact (B : Stage ↥L.block) (i) : IsCompact (L.piece B i) :=
  (L.cell_compact i).image B.cf

theorem piece_target (r : Projection L.stage B) (i) :
    r.q '' L.piece B i = L.patch i := by
  unfold piece
  rw [image_image]
  exact (congrArg (fun g => g '' L.cell i) (funext r.proj)).trans (L.cell_target i)

theorem piece_cover (full : Full B) (x : B.X) : ∃ i, x ∈ L.piece B i := by
  obtain ⟨p,rfl⟩ := full x
  obtain ⟨i,h⟩ := L.cell_cover p
  exact ⟨i,p,h,rfl⟩

def incident (B : Stage ↥L.block) (x : B.X) : Set B.X :=
  ⋃ i : {i // x ∈ L.piece B i}, L.piece B i.val

def localTarget (B : Stage ↥L.block) (x : B.X) : Set ↥K.points :=
  ⋃ i : {i // x ∈ L.piece B i}, L.patch i.val

theorem incident_compact (B : Stage ↥L.block) (x : B.X) : IsCompact (L.incident B x) :=
  isCompact_iUnion fun i => L.piece_compact B i.val

theorem incident_target (r : Projection L.stage B) (x : B.X) :
    r.q '' L.incident B x = L.localTarget B x := by
  unfold incident localTarget
  rw [image_iUnion]
  simp_rw [L.piece_target r]

theorem incident_neighborhood (full : Full B) (x : B.X) : x ∈ interior (L.incident B x) := by
  let C := ⋃ i : {i // x ∉ L.piece B i}, L.piece B i.val
  have cl : IsClosed C := isClosed_iUnion_of_finite fun i => (L.piece_compact B i.val).isClosed
  have sub : Cᶜ ⊆ L.incident B x := by
    intro y hy
    obtain ⟨i,hi⟩ := L.piece_cover full y
    by_cases h : x ∈ L.piece B i
    · exact mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩
    exact False.elim (hy (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩))
  apply interior_maximal sub cl.isOpen_compl
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact i.property hi


/-- Two lifted copies agree over their entire original intersection
as soon as they meet somewhere. -/
theorem coincide_of_meet (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) {i j : Fin n} (meet : (L.piece B i ∩ L.piece B j).Nonempty)
    {p q : B.X} (hp : p ∈ L.piece B i) (hq : q ∈ L.piece B j)
    (eq : r.q p = r.q q) : p = q := by
  obtain ⟨z,⟨x,hx,xz⟩,⟨y,hy,yz⟩⟩ := meet
  have h := xz.trans yz.symm
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  rw [r.proj,r.proj] at eq
  exact tr.whole (i,j) ⟨(x,y),⟨hx,hy,Subtype.ext (r.down h)⟩,h⟩
    (a,b) ⟨ha,hb,Subtype.ext eq⟩

/-- Over a single patch the inverse to projection can be computed
by pairing the chosen point with any point of the source patch. -/
theorem piece_homeomorph (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (i : Fin n) :
    ∃ e : ↥(L.patch i) ≃ₜ ↥(L.piece B i), (∀ p, (e.symm p).val = r.q p.val) ∧
      ∀ y (z : L.S i), (e y).val = B.f ⟨(z.val,y.val),
        mem_iUnion.mpr ⟨i,z.property,y.property⟩⟩ := by
  let b (z : L.S i) (y : L.patch i) : L.block :=
    ⟨(z.val,y.val),mem_iUnion.mpr ⟨i,z.property,y.property⟩⟩
  have mem (z : L.S i) (y : L.patch i) : B.f (b z y) ∈ L.piece B i :=
    ⟨b z y,⟨z.property,y.property⟩,rfl⟩
  have inj : InjOn r.q (L.piece B i) := fun x hx _ hy =>
    L.coincide_of_meet tr r ⟨x,hx,hx⟩ hx hy
  obtain ⟨u,hu⟩ := L.nonempty i
  let z : L.S i := ⟨u,hu⟩
  let g (y : L.patch i) : L.piece B i := ⟨B.f (b z y),mem z y⟩
  have maps : MapsTo r.q (L.piece B i) (L.patch i) := by
    rw [← L.piece_target r i]
    exact mapsTo_image _ _
  let q := maps.restrict _ _ _
  have proj (y : L.patch i) : q (g y) = y := Subtype.ext (r.proj (b z y))
  have inv (p : L.piece B i) : g (q p) = p :=
    Subtype.ext (inj (g (q p)).property p.property (congrArg Subtype.val (proj (q p))))
  have cg : Continuous g := (B.cf.comp (show Continuous (b z) from
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _
  let e : ↥(L.patch i) ≃ₜ ↥(L.piece B i) :=
    ⟨⟨g,q,proj,inv⟩,cg,r.cont.restrict maps⟩
  refine ⟨e,fun _ => rfl,fun y w => inj (e y).property (mem w y) ?_⟩
  exact (r.proj (b z y)).trans (r.proj (b w y)).symm

theorem projection_inter (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) {i j : Fin n} (meet : (L.piece B i ∩ L.piece B j).Nonempty) :
    r.q '' (L.piece B i ∩ L.piece B j) = L.patch i ∩ L.patch j := by
  rw [← L.piece_target r i, ← L.piece_target r j]
  refine Set.Subset.antisymm (image_inter_subset _ _ _) ?_
  rintro y ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩
  obtain rfl := L.coincide_of_meet tr r meet hu hv (eu.trans ev.symm)
  exact ⟨u,⟨hu,hv⟩,eu⟩

theorem inj_incident (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) : InjOn r.q (L.incident B x) := by
  intro p hp q hq eq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  exact L.coincide_of_meet tr r (i := i.val) (j := j.val)
    ⟨x,i.property,j.property⟩ hi hj eq

theorem chart (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) :
    ∃ e : ↥(L.incident B x) ≃ₜ ↥(L.localTarget B x), ∀ y, (e y).val = r.q y.val := by
  letI : CompactSpace ↥(L.incident B x) := isCompact_iff_compactSpace.mp (L.incident_compact B x)
  have maps : MapsTo r.q (L.incident B x) (L.localTarget B x) := by
    intro y hy
    rw [← L.incident_target r x]
    exact ⟨y,hy,rfl⟩
  let q := maps.restrict _ _ _
  have bij : Bijective q := by
    constructor
    · exact fun p q e => Subtype.ext
        (L.inj_incident tr r x p.property q.property (congrArg Subtype.val e))
    intro y
    obtain ⟨y,mem⟩ := y
    rw [← L.incident_target r x] at mem
    obtain ⟨p,hp,eq⟩ := mem
    exact ⟨⟨p,hp⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective q bij
  have ce : Continuous e := r.cont.restrict maps
  exact ⟨ce.homeoOfEquivCompactToT2,fun _ => rfl⟩

theorem target_open_at_graph (B : Stage ↥L.block) (z : StandardDisk) :
    f z ∈ interior (L.localTarget B (B.f (L.graph z))) := by
  obtain ⟨i,hi⟩ := L.cover z
  let U : Set ↥K.points := {y | a < y.val (L.v i)}
  have op : IsOpen U := isOpen_lt continuous_const
    ((continuous_apply (L.v i)).comp continuous_subtype_val)
  have mem : B.f (L.graph z) ∈ L.piece B i :=
    ⟨L.graph z,⟨hi,(L.inside z i hi).le⟩,rfl⟩
  have sub : U ⊆ L.localTarget B (B.f (L.graph z)) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨i,mem⟩,(show a < y.val (L.v i) from hy).le⟩
  exact interior_maximal sub op (L.inside z i hi)

theorem chart_strict (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) (hx : r.q x ∈ interior (L.localTarget B x)) :
    ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e := by
  obtain ⟨e,proj⟩ := L.chart tr r x
  let s : ↥(L.localTarget B x) → B.X := fun y => (e.symm y).val
  have cs : Continuous s := e.symm.continuous.subtype_val
  have sec (y) : r.q (s y) = y.val :=
    (proj (e.symm y)).symm.trans (congrArg Subtype.val (e.apply_symm_apply y))
  have li : IsLocallyInjective r.q := fun z => ⟨interior _,isOpen_interior,
    L.incident_neighborhood full z,(L.inj_incident tr r z).mono interior_subset⟩
  let b : ↥(L.incident B x) := ⟨x,interior_subset (L.incident_neighborhood full x)⟩
  have hy : (e b).val ∈ interior (L.localTarget B x) := by rw [proj]; exact hx
  obtain ⟨u,mem,eq⟩ := chart_at_section r.cont li cs sec (e b) hy
  have same : s (e b) = x := congrArg Subtype.val (e.symm_apply_apply b)
  rw [same] at mem
  exact ⟨u,mem,eq⟩

theorem graph_charts (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) : IsLocalHomeomorphOn r.q (range (B.f ∘ L.graph)) := by
  rintro _ ⟨z,rfl⟩
  apply L.chart_strict full tr r
  rw [Function.comp_apply,r.proj]
  exact L.target_open_at_graph B z

/-- Every level is locally homeomorphic to a union of incident
truncated stars. At each point along the lifted disk the target of
the local chart contains a full neighborhood in the original space. -/
structure Last (B : Stage ↥L.block) (m : ℕ) : Prop where
  chain : Chain (Move Full (fun _ p => p.Two)) (imageStage L.stage) B m
  full : Full B
  bound : m ≤ n.choose 2
  terminal : TerminalImage B
  disk : Continuous (B.f ∘ L.graph)
  tracks : Tracks (coincidences (imageStage L.stage) L.cell) B
  projection : ∃ r : Projection L.stage B, ∀ z, r.q (B.f (L.graph z)) = f z

variable {L}

theorem Last.charts (h : L.Last B m) :
    ∃ r : Projection L.stage B, ∀ x : B.X,
      ∃ e : ↥(L.incident B x) ≃ₜ ↥(L.localTarget B x), ∀ y, (e y).val = r.q y.val := by
  obtain ⟨r,_⟩ := h.projection
  exact ⟨r,L.chart h.tracks r⟩

theorem Last.locally_injective (h : L.Last B m) (r : Projection L.stage B) :
    IsLocallyInjective r.q := by
  intro x
  exact ⟨interior (L.incident B x),isOpen_interior,L.incident_neighborhood h.full x,
    (L.inj_incident h.tracks r x).mono interior_subset⟩

theorem Last.closed_boundary (h : L.Last B m) (b : IsClosedEmbedding (f ∘ diskBoundary)) :
    IsClosedEmbedding ((B.f ∘ L.graph) ∘ diskBoundary) := by
  obtain ⟨r,hr⟩ := h.projection
  have c : Continuous diskBoundary :=
    diskPoint_spans.1.comp (continuous_id.prodMk continuous_const)
  apply (h.disk.comp c).isClosedEmbedding
  intro s t eq
  apply b.injective
  exact (hr _).symm.trans ((congrArg r.q eq).trans (hr _))


theorem Last.connected (h : L.Last B m) (cf : Continuous f) :
    ConnectedSpace B.X := by
  letI := L.contractible cf
  exact Function.Surjective.connectedSpace h.full B.cf

variable (L)

theorem tracks_of_chain
    (c : Chain (Move Full (fun _ p => p.Two)) (imageStage L.stage) B m) :
    Tracks (coincidences (imageStage L.stage) L.cell) B :=
  c.track_full (L.cell_coincidences L.inter_preconnected) (tracks_initial _ _ L.cell_cover)

theorem lift_of_contractible (cf : Continuous f) (ctr : ContractibleSpace ↥L.block) :
    ∃ B : Stage ↥L.block, ∃ m, L.Last B m := by
  letI : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  letI := ctr
  obtain ⟨B,m,h,hf,bnd,t⟩ := last_patches L.stage L.cell L.cell_cover L.cell_nonempty
    (L.cell_coincidences L.inter_preconnected)
  obtain ⟨r⟩ := h.projects_image
  exact ⟨B,m,h,hf,bnd,t,B.cf.comp (L.graph_cont cf),L.tracks_of_chain h,
    r,fun z => r.proj (L.graph z)⟩

theorem lift (cf : Continuous f) : ∃ B : Stage ↥L.block, ∃ m, L.Last B m :=
  L.lift_of_contractible cf (L.contractible cf)

end
end WeakSakuma.StarGraph
end
