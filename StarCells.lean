module

public import StarNerve

/-!
# Finite polyhedral realization of every ascent level

For each lifted piece i, use the barycentric coordinate of its label
on the open enlargement of i and use zero elsewhere. On each lifted
piece this is a linear function of the original coordinates. The extra
coordinates separate the different preimages of the same base point.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

theorem enlarged_on_piece (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    {p : B.X} {j : Fin n} (hj : p ∈ L.piece B j) (i : Fin n) :
    p ∈ L.enlarged r i ↔ 0 < (r.q p).val (L.v i) ∧ (L.piece B i ∩ L.piece B j).Nonempty := by
  refine ⟨fun hp => ⟨hp.1,hp.2 _ hj⟩,?_⟩
  rintro ⟨pos,h⟩
  obtain ⟨y,_,big⟩ := bw_center small dim (r.q p)
  have mem : y ∈ L.patch j := (big _ (L.piece_sub r j hj).1).le
  rw [← L.piece_target r j] at mem
  obtain ⟨q,hq,eq⟩ := mem
  subst y
  refine ⟨pos,fun k hk => ⟨q,L.mem_piece_of_meet tr r h hq (big _ pos).le,?_⟩⟩
  exact L.mem_piece_of_meet tr r ⟨p,hk,hj⟩ hq (big _ (L.piece_sub r k hk).1).le

open scoped Classical in
def coordinates (r : Projection L.stage B) (p : B.X) : (V → ℝ) × (Fin n → ℝ) :=
  ((r.q p).val,fun i => if p ∈ L.enlarged r i then (r.q p).val (L.v i) else 0)

open scoped Classical in
def linearCopy (B : Stage ↥L.block) (j : Fin n) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) × (Fin n → ℝ) :=
  LinearMap.id.prod (LinearMap.pi fun i =>
    if (L.piece B i ∩ L.piece B j).Nonempty then LinearMap.proj (L.v i) else 0)

theorem linear_on_piece (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    {p : B.X} {j : Fin n} (hj : p ∈ L.piece B j) :
    L.coordinates r p = L.linearCopy B j (r.q p).val := by
  classical
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [coordinates,linearCopy,LinearMap.prod_apply,
    L.enlarged_on_piece tr r small dim hj i]
  by_cases h : (L.piece B i ∩ L.piece B j).Nonempty
  · by_cases pos : 0 < (r.q p).val (L.v i)
    · simp [h,pos]
    have z := le_antisymm (le_of_not_gt pos) (K.nonneg _ (r.q p).property (L.v i))
    simp [h,z]
  simp [h]

theorem coordinates_continuous (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    Continuous (L.coordinates r) := by
  apply (locallyFinite_of_finite (L.piece B)).continuous
  · exact eq_univ_of_forall (fun p => mem_iUnion.mpr (L.piece_cover full p))
  · exact fun j => (L.piece_compact B j).isClosed
  intro j
  exact ((L.linearCopy B j).continuous_of_finiteDimensional.comp
    r.cont.subtype_val).continuousOn.congr fun _ h => L.linear_on_piece tr r small dim h

theorem coordinates_embedding (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    IsClosedEmbedding (L.coordinates r) := by
  letI : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  letI : CompactSpace B.X := full.compact
  apply (L.coordinates_continuous full tr r small dim).isClosedEmbedding
  intro p q eq
  obtain ⟨i,hi⟩ := L.piece_cover full p
  obtain ⟨j,hj⟩ := L.piece_cover full q
  have same : r.q p = r.q q := Subtype.ext (congrArg Prod.fst eq)
  have h : q ∈ L.enlarged r i := by
    by_contra hq
    have eqi := congrFun (congrArg Prod.snd eq) i
    simp only [coordinates,if_pos (L.piece_sub r i hi),if_neg hq] at eqi
    exact (L.piece_sub r i hi).1.ne' eqi
  exact L.coincide_of_meet tr r (h.2 j hj) hi hj same


section Cell
variable (v : V) (a : ℝ) (s : Set V)

/-- An original simplex truncated to keep the coordinate v at least a. -/
def truncated (v : V) (a : ℝ) (s : Set V) : Set (V → ℝ) :=
  {x | (∀ w, 0 ≤ x w) ∧ (∑ w, x w) = 1 ∧ (∀ w ∉ s, x w = 0) ∧ a ≤ x v}

open scoped Classical in
def corner (v : V) (a : ℝ) (w u : V) : ℝ :=
  (if u = v then a else 0) + (if u = w then 1-a else 0)

theorem convex_truncated : Convex ℝ (truncated v a s) := by
  rintro x ⟨xn,xt,xs,xv⟩ y ⟨yn,yt,ys,yv⟩ b c hb hc hbc
  refine ⟨fun w => add_nonneg (mul_nonneg hb (xn w)) (mul_nonneg hc (yn w)),?_,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      xt,yt,mul_one,hbc]
  · intro w hw
    simp [xs w hw,ys w hw]
  have le := add_le_add (mul_le_mul_of_nonneg_left xv hb) (mul_le_mul_of_nonneg_left yv hc)
  rw [← add_mul,hbc,one_mul] at le
  exact le

theorem corner_mem (ha : 0 < a) (hl : a < 1) (hv : v ∈ s) {w : V} (hw : w ∈ s) :
    corner v a w ∈ truncated v a s := by
  classical
  refine ⟨fun u => ?_,?_,fun u hu => ?_,?_⟩
  · unfold corner
    split <;> split <;> linarith
  · simp only [corner,Finset.sum_add_distrib]
    simp
  · have n : u ≠ v := fun h => hu (h.symm ▸ hv)
    have m : u ≠ w := fun h => hu (h.symm ▸ hw)
    simp [corner,n,m]
  simp only [corner,if_true]
  split <;> linarith

theorem truncated_hull (ha : 0 < a) (hl : a < 1) (hv : v ∈ s) :
    truncated v a s = convexHull ℝ (corner v a '' s) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min (image_subset_iff.mpr
    fun _ hw => corner_mem v a s ha hl hv hw) (convex_truncated v a s))
  rintro x ⟨xn,xt,xs,xv⟩
  let b (u : V) := if u = v then a else 0
  let t (u : V) := (x u - b u) * (1-a)⁻¹
  have hpos : 0 < 1-a := sub_pos.mpr hl
  have nonneg (u : V) (_ : u ∈ s.toFinset) : 0 ≤ t u := by
    apply mul_nonneg _ (inv_nonneg.mpr hpos.le)
    unfold b
    split
    · subst u
      exact sub_nonneg.mpr xv
    exact sub_nonneg.mpr (xn _)
  have mass : ∑ u ∈ s.toFinset, x u = 1 :=
    (Finset.sum_subset (Finset.subset_univ _)
      (fun u _ h => xs u (by simpa using h))).trans xt
  have total : ∑ u ∈ s.toFinset, t u = 1 := by
    simp only [t,← Finset.sum_mul,Finset.sum_sub_distrib,mass]
    have sb : ∑ u ∈ s.toFinset, b u = a := by simp [b,hv]
    rw [sb,mul_inv_cancel₀ hpos.ne']
  have bary : ∑ u ∈ s.toFinset, t u • corner v a u = x := by
    funext w
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,corner,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,total,one_mul]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq]
    by_cases h : w ∈ s
    · rw [if_pos (Set.mem_toFinset.mpr h)]
      change b w + (x w - b w) * (1 - a)⁻¹ * (1-a) = x w
      rw [mul_assoc,inv_mul_cancel₀ hpos.ne',mul_one,add_sub_cancel]
    have n : w ≠ v := fun e => h (e.symm ▸ hv)
    simp [n,h,xs w h]
  rw [← bary]
  exact (convex_convexHull ℝ _).sum_mem nonneg total fun u hu =>
    subset_convexHull ℝ _ ⟨u,Set.mem_toFinset.mp hu,rfl⟩

end Cell


/-- Index by a patch and the support of an original simplex containing
its distinguished label. -/
def indices : Set (Fin n × Set V) :=
  {p | L.v p.1 ∈ p.2 ∧ ∃ y ∈ K.points, ∀ w, w ∈ p.2 ↔ y w ≠ 0}

def vertices (B : Stage ↥L.block) (p : L.indices) : Set ((V → ℝ) × (Fin n → ℝ)) :=
  (L.linearCopy B p.val.1 ∘ corner (L.v p.val.1) a) '' p.val.2

theorem hull_vertices (B : Stage ↥L.block) (p : L.indices) (small : a < 1/4) :
    convexHull ℝ (L.vertices B p) =
    L.linearCopy B p.val.1 '' truncated (L.v p.val.1) a p.val.2 := by
  rw [truncated_hull _ _ _ L.pos (by linarith) p.property.1,LinearMap.image_convexHull,image_image]
  rfl

theorem vertex_count (B : Stage ↥L.block) (p : L.indices)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    (L.vertices B p).Finite ∧ (L.vertices B p).ncard ≤ 4 := by
  obtain ⟨y,hy,supp⟩ := p.property.2
  refine ⟨(toFinite _).image _,(Set.ncard_image_le (f := L.linearCopy B p.val.1 ∘
    corner (L.v p.val.1) a) (toFinite p.val.2)).trans ?_⟩
  rw [show p.val.2 = {v | y v ≠ 0} from Set.ext supp]
  exact dim y hy

theorem range_coordinates (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    range (L.coordinates r) = ⋃ p : L.indices, convexHull ℝ (L.vertices B p) := by
  simp_rw [L.hull_vertices B _ small]
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨j,hj⟩ := L.piece_cover full q
    let x := r.q q
    let s := {v | x.val v ≠ 0}
    have hmem : (j,s) ∈ L.indices := ⟨(L.piece_sub r j hj).1.ne',x.val,x.property,fun _ => Iff.rfl⟩
    refine mem_iUnion.mpr ⟨⟨(j,s),hmem⟩,x.val,?_,(L.linear_on_piece tr r small dim hj).symm⟩
    exact ⟨K.nonneg _ x.property,K.total _ x.property,fun _ h => not_not.mp h,L.projected r hj⟩
  intro h
  obtain ⟨p,x,⟨xn,xt,xs,xa⟩,rfl⟩ := mem_iUnion.mp h
  obtain ⟨y,hy,supp⟩ := p.property.2
  have hx : x ∈ K.points := K.face y hy x xn xt (fun v hv => xs v (fun h => (supp v).mp h hv))
  have mem : (⟨x,hx⟩ : K.points) ∈ L.patch p.val.1 := xa
  rw [← L.piece_target r p.val.1] at mem
  obtain ⟨q,hq,eq⟩ := mem
  exact ⟨q,(L.linear_on_piece tr r small dim hq).trans
    (congrArg (L.linearCopy B p.val.1) (congrArg Subtype.val eq))⟩

/-- A concrete embedding of an ascent level as a finite union of convex
hulls of at most four points. The first projection recovers the original
barycentric coordinates. This cover need not be face-to-face. -/
theorem polyhedral (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    ∃ e : B.X → (V → ℝ) × (Fin n → ℝ), IsClosedEmbedding e ∧
      (∀ p, (e p).1 = (r.q p).val) ∧
      ∃ S : Set (Set ((V → ℝ) × (Fin n → ℝ))), S.Finite ∧
        (∀ s ∈ S, s.Finite ∧ s.ncard ≤ 4) ∧ range e = ⋃ s ∈ S, convexHull ℝ s := by
  refine ⟨L.coordinates r,L.coordinates_embedding full tr r small dim,fun _ => rfl,
    range (L.vertices B),finite_range _,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact L.vertex_count B p dim
  rw [L.range_coordinates full tr r small dim]
  ext x
  constructor
  · intro h
    obtain ⟨p,hp⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨_,mem_range_self p,hp⟩
  intro h
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := mem_iUnion₂.mp h
  exact mem_iUnion.mpr ⟨p,hp⟩


variable {C : Stage ↥L.block}

/-- Forget the source copy and assign the linear coordinates of the
corresponding copy in the lower level. -/
def toCopy (B : Stage ↥L.block) (j : Fin n) :
    ((V → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (V → ℝ) × (Fin n → ℝ) :=
  (L.linearCopy B j).comp (LinearMap.fst ℝ _ _)

/-- The projection between two levels is linear on each of the specified
convex cells and takes it onto the corresponding cell in the lower level. -/
theorem projection_linear (full : Full C)
    (trB : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (trC : Tracks (coincidences (imageStage L.stage) L.cell) C)
    (r : Projection L.stage B) (s : Projection L.stage C) (d : Projection B C)
    (small : a < 1/4) (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    (p : L.indices) :
    (L.toCopy B p.val.1 '' (convexHull ℝ (L.vertices C p)) = convexHull ℝ (L.vertices B p)) ∧
    ∀ q, L.coordinates s q ∈ convexHull ℝ (L.vertices C p) →
      L.coordinates r (d.q q) = L.toCopy B p.val.1 (L.coordinates s q) := by
  rw [L.hull_vertices C p small,L.hull_vertices B p small]
  constructor
  · rw [image_image]
    rfl
  rintro q ⟨x,⟨xn,xt,xs,xa⟩,he⟩
  obtain ⟨y,hy,supp⟩ := p.property.2
  have hx : x ∈ K.points := K.face y hy x xn xt (fun v hv => xs v (fun h => (supp v).mp h hv))
  have mem : (⟨x,hx⟩ : K.points) ∈ L.patch p.val.1 := xa
  rw [← L.piece_target s p.val.1] at mem
  obtain ⟨u,hu,eq⟩ := mem
  have same : L.coordinates s u = L.coordinates s q :=
    (L.linear_on_piece trC s small dim hu).trans
      ((congrArg (L.linearCopy C p.val.1) (congrArg Subtype.val eq)).trans he)
  obtain rfl := (L.coordinates_embedding full trC s small dim).injective same
  obtain ⟨z,hz,rfl⟩ := hu
  rw [d.proj,L.linear_on_piece trB r small dim (j := p.val.1) ⟨z,hz,rfl⟩,r.proj]
  change L.linearCopy B p.val.1 (L.stage.f z).val = L.linearCopy B p.val.1 (s.q (C.f z)).val
  rw [s.proj]

end
end WeakSakuma.StarGraph
end
