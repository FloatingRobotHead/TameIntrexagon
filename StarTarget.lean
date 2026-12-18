module

public import StarTower
public import Frontier

/-!
# The frontier of a union of lifted stars

A point of an ascent level has a full coordinate neighborhood in the
original space precisely when one of its incident labels is strict.
At all other points the incident labels determine a level set.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

/-- Distinct labels of the lifted patches containing a given point. -/
def labels (B : Stage ↥L.block) (x : B.X) : Finset V :=
  (finite_range fun i : {i // x ∈ L.piece B i} => L.v i.val).toFinset

theorem mem_labels {x : B.X} {v : V} :
    v ∈ L.labels B x ↔ ∃ i, x ∈ L.piece B i ∧ L.v i = v := by
  simp [labels]

theorem labels_nonempty (full : Full B) (x : B.X) : (L.labels B x).Nonempty := by
  obtain ⟨i,hi⟩ := L.piece_cover full x
  exact ⟨L.v i,L.mem_labels.mpr ⟨i,hi,rfl⟩⟩

theorem label_le (r : Projection L.stage B) (x : B.X) (v : V)
    (hv : v ∈ L.labels B x) : a ≤ (r.q x).val v := by
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  have mem : r.q x ∈ L.patch i := by
    rw [← L.piece_target r i]
    exact ⟨x,hi,rfl⟩
  exact mem

theorem mem_target (x : B.X) (y : ↥K.points) :
    y ∈ L.localTarget B x ↔ ∃ v ∈ L.labels B x, a ≤ y.val v := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨L.v i.val,L.mem_labels.mpr ⟨i.val,i.property,rfl⟩,hi⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩

/-- The segment to a vertex with large coordinate exits all incident
stars immediately if every distinguished coordinate is tied. -/
theorem target_interior (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (x : B.X) (y : ↥K.points) :
    y ∈ interior (L.localTarget B x) ↔ ∃ i, x ∈ L.piece B i ∧ a < y.val (L.v i) := by
  classical
  constructor
  · intro hy
    by_contra! h
    obtain ⟨w,hw⟩ := large y
    let p : ↥K.points := ⟨fun v => if v = w then 1 else 0,by
      apply K.face _ y.property
      · intro v
        split <;> norm_num
      · simp
      · intro v hv
        have ne : v ≠ w := by
          intro e
          subst v
          exact (L.pos.trans hw).ne' hv
        exact if_neg ne⟩
    have sub (v) (hv : y.val v = 0) : p.val v = 0 := by
      have ne : v ≠ w := by
        intro e
        subst v
        exact (L.pos.trans hw).ne' hv
      exact if_neg ne
    have cont : Continuous (line y p sub) :=
      continuous_line continuous_const continuous_const continuous_id (fun _ => sub)
    have cl : (0:I) ∈ closure (Ioi 0) :=
      mem_closure_iff_nhdsWithin_neBot.mpr (nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩)
    obtain ⟨t,ht,pt⟩ := mem_closure_iff.mp cl _ (isOpen_interior.preimage cont)
      (by rw [mem_preimage,line_zero]; exact hy)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (interior_subset (show line y p sub t ∈
      interior (L.localTarget B x) from ht))
    have le := h i.val i.property
    have ne : L.v i.val ≠ w := fun e => hw.not_ge (e ▸ le)
    have z : p.val (L.v i.val) = 0 := if_neg ne
    change a ≤ (1-t.val) * y.val (L.v i.val) + t.val * p.val (L.v i.val) at hi
    rw [z,mul_zero,add_zero] at hi
    have hh := hi.trans (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr t.property.2))
    linarith [mul_pos (show 0 < t.val from pt) L.pos]
  rintro ⟨i,hx,hi⟩
  let U : Set ↥K.points := {p | a < p.val (L.v i)}
  have op : IsOpen U := isOpen_lt continuous_const
    ((continuous_apply (L.v i)).comp continuous_subtype_val)
  have sub : U ⊆ L.localTarget B x := fun p hp =>
    mem_iUnion.mpr ⟨⟨i,hx⟩,(show a < p.val (L.v i) from hp).le⟩
  exact interior_maximal sub op hi

theorem regular_iff (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w) (x : B.X) :
    (∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e) ↔
    ∃ i, x ∈ L.piece B i ∧ a < (r.q x).val (L.v i) := by
  rw [← L.target_interior large x (r.q x)]
  refine ⟨?_,L.chart_strict full tr r x⟩
  rintro ⟨e,he,eq⟩
  rw [← L.incident_target r x,eq,mem_interior_iff_mem_nhds]
  exact e.image_mem_nhds he (mem_interior_iff_mem_nhds.mp (L.incident_neighborhood full x))


theorem labels_eq_of_irregular (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w) (x : B.X)
    (hx : ¬ ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e) :
    ∀ v ∈ L.labels B x, (r.q x).val v = a := by
  intro v hv
  refine le_antisymm (le_of_not_gt ?_) (L.label_le r x v hv)
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  exact fun h => hx ((L.regular_iff full tr r large x).mpr ⟨i,hi,h⟩)

theorem target_region (x : B.X) :
    L.localTarget B x = Frontier.region K (L.labels B x) a :=
  Set.ext (L.mem_target x)

/-- Restrict an ambient product chart to a half space in its second coordinate.
The chart on the lifted space is taken on the interior of the incident patches. -/
theorem restrict_chart {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    {D : Set X} {T : Set Y} {q : X → Y} (cq : Continuous q)
    (e : ↥D ≃ₜ ↥T) (eq : ∀ y, (e y).val = q y.val)
    {U : Set Y} (hu : IsOpen U) {W : Set (F × ℝ)} (hw : IsOpen W)
    (k : ↥U ≃ₜ ↥W) (cut : ∀ y, y.val ∈ T ↔ 0 ≤ (k y).val.2)
    (x : X) (hx : x ∈ interior D) (hqx : q x ∈ U) :
    ∃ P : Set X, IsOpen P ∧ x ∈ P ∧ P ⊆ interior D ∧ ∃ c : ↥P → F × ↥(Ici (0:ℝ)), IsOpenEmbedding c ∧
    ∀ p, ∃ hy : q p.val ∈ U, ((c p).1,(c p).2.val) = (k ⟨q p.val,hy⟩).val := by
  let P := interior D ∩ q ⁻¹' U
  have op : IsOpen P := isOpen_interior.inter (hu.preimage cq)
  let d (p : P) : D := ⟨p.val,interior_subset p.property.1⟩
  let u (p : P) : U := ⟨q p.val,p.property.2⟩
  have de : IsEmbedding d := IsEmbedding.subtypeVal.codRestrict D (fun p => interior_subset p.property.1)
  have ue : IsEmbedding u := by
    have sub : IsEmbedding (fun p : P => q p.val) := by
      have h := IsEmbedding.subtypeVal.comp (e.isEmbedding.comp de)
      convert h using 1
      exact funext fun p => (eq (d p)).symm
    exact sub.codRestrict U (fun p => p.property.2)
  have nonneg (p : P) : 0 ≤ (k (u p)).val.2 := by
    rw [← cut]
    change q p.val ∈ T
    exact (eq (d p)) ▸ (e (d p)).property
  let c (p : P) : F × ↥(Ici (0:ℝ)) := ((k (u p)).val.1,⟨(k (u p)).val.2,nonneg p⟩)
  refine ⟨P,op,⟨hx,hqx⟩,inter_subset_left,c,?_,fun p => ⟨p.property.2,rfl⟩⟩
  let j : F × ↥(Ici (0:ℝ)) → F × ℝ := Prod.map id Subtype.val
  have cj : Continuous j := continuous_fst.prodMk continuous_snd.subtype_val
  have ce : IsEmbedding c := by
    have h := k.continuous.comp ue.continuous
    have cc : Continuous c := h.subtype_val.fst.prodMk (h.subtype_val.snd.subtype_mk _)
    exact IsEmbedding.of_comp cc cj (IsEmbedding.subtypeVal.comp (k.isEmbedding.comp ue))
  have rel : IsOpen (e '' (Subtype.val ⁻¹' interior D)) :=
    e.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)
  obtain ⟨R,ro,he⟩ := isOpen_induced_iff.mp rel
  let O : Set (F × ℝ) := Subtype.val '' (k '' (Subtype.val ⁻¹' R))
  have oo : IsOpen O := hw.isOpenMap_subtype_val _
    (k.isOpenMap _ (ro.preimage continuous_subtype_val))
  have image : range c = j ⁻¹' O := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨k (u p),⟨u p,?_,rfl⟩,rfl⟩
      have t : e (d p) ∈ Subtype.val ⁻¹' R := by
        rw [he]
        exact ⟨d p,p.property.1,rfl⟩
      rw [mem_preimage,eq] at t
      exact t
    rintro ⟨w,⟨y,hy,rfl⟩,hs⟩
    have ty : y.val ∈ T := (cut y).mpr (by rw [hs]; exact z.2.property)
    have t : (⟨y.val,ty⟩ : T) ∈ e '' (Subtype.val ⁻¹' interior D) := by
      rw [← he]
      exact hy
    obtain ⟨p,hp,hp'⟩ := t
    have ep : q p.val = y.val := (eq p).symm.trans (congrArg Subtype.val hp')
    let b : P := ⟨p.val,hp,by rw [mem_preimage,ep]; exact y.property⟩
    have eb : u b = y := Subtype.ext ep
    have inj : Injective j := fun a b h =>
      Prod.ext (congrArg (@Prod.fst F ℝ) h) (Subtype.ext (congrArg (@Prod.snd F ℝ) h))
    refine ⟨b,inj ?_⟩
    change (k (u b)).val = j z
    rw [eb,hs]
  exact ⟨ce,image ▸ oo.preimage cj⟩


theorem regular_nearby_iff (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (x p : B.X) (hp : p ∈ interior (L.incident B x)) :
    (∃ e : OpenPartialHomeomorph B.X ↥K.points, p ∈ e.source ∧ r.q = e) ↔
    0 < Frontier.height (L.labels B x) (L.labels_nonempty full x) a (r.q p).val := by
  rw [Frontier.height,Finset.lt_sup'_iff]
  constructor
  · rintro ⟨e,he,eq⟩
    have hh : r.q p ∈ interior (L.localTarget B x) := by
      rw [← L.incident_target r x,eq,mem_interior_iff_mem_nhds]
      exact e.image_mem_nhds he (mem_interior_iff_mem_nhds.mp hp)
    obtain ⟨i,hi,h⟩ := (L.target_interior large x _).mp hh
    exact ⟨L.v i,L.mem_labels.mpr ⟨i,hi,rfl⟩,sub_pos.mpr h⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  have strict := sub_pos.mp h
  have mem : r.q p ∈ L.patch i := strict.le
  rw [← L.piece_target r i] at mem
  obtain ⟨q,hq,hqp⟩ := mem
  have hinc : q ∈ L.incident B x := mem_iUnion.mpr ⟨⟨i,hi⟩,hq⟩
  obtain rfl := L.inj_incident tr r x (interior_subset hp) hinc hqp.symm
  exact (L.regular_iff full tr r large _).mpr ⟨i,hq,strict⟩

/-- At a point without a full projection chart, a neighborhood embeds openly
in the product of the level set and a closed half-line. Its frontier in the
projection is exactly the zero slice. In projection to the original complex,
the move to that slice preserves the support of every point. -/
theorem frontier_chart (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w) (x : B.X)
    (hx : ¬ ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e) :
    ∃ P : Set B.X, IsOpen P ∧ x ∈ P ∧
    ∃ c : ↥P → ↥(Frontier.face K (L.labels B x) (L.labels_nonempty full x) a) × ↥(Ici (0:ℝ)),
    IsOpenEmbedding c ∧
    (∀ p, (c p).2.val = Frontier.height (L.labels B x) (L.labels_nonempty full x) a
      (r.q p.val).val) ∧
    (∀ p, (∃ e : OpenPartialHomeomorph B.X ↥K.points, p.val ∈ e.source ∧ r.q = e) ↔
      0 < (c p).2.val) ∧
    (∀ p i, (c p).1.val.val i = 0 ↔ (r.q p.val).val i = 0) ∧
    (∀ p, p.val = x → (c p).1.val = r.q x ∧ (c p).2.val = 0) := by
  classical
  obtain ⟨e,eq⟩ := L.chart tr r x
  obtain ⟨w,hw⟩ := large (r.q x)
  obtain ⟨U,ou,xu,W,ow,k,ht,cut,supp,center⟩ := Frontier.chart (L.labels B x)
    (L.labels_nonempty full x) L.pos (r.q x) (L.labels_eq_of_irregular full tr r large x hx) w hw
  rw [← L.target_region x] at cut
  obtain ⟨P,op,xp,ps,c,oc,hc⟩ := restrict_chart r.cont e eq ou ow k cut x
    (L.incident_neighborhood full x) xu
  have height (p : P) : (c p).2.val =
      Frontier.height (L.labels B x) (L.labels_nonempty full x) a (r.q p.val).val := by
    obtain ⟨hy,hy'⟩ := hc p
    exact (congrArg Prod.snd hy').trans (ht ⟨r.q p.val,hy⟩)
  refine ⟨P,op,xp,c,oc,height,?_,?_,?_⟩
  · intro p
    rw [height]
    exact L.regular_nearby_iff full tr r large x p.val (ps p.property)
  · intro p i
    obtain ⟨hy,hy'⟩ := hc p
    have hh := congrArg Prod.fst hy'
    simp only at hh
    rw [hh]
    exact supp _ i
  intro p hp
  obtain ⟨hy,hy'⟩ := hc p
  obtain ⟨e₁,e₂⟩ := center ⟨r.q p.val,hy⟩ (congrArg r.q hp)
  exact ⟨(congrArg Subtype.val (congrArg Prod.fst hy')).trans e₁,(congrArg Prod.snd hy').trans e₂⟩

end
end WeakSakuma.StarGraph
end
