module

public import Winding

/-!
# Truncating vertex stars inside a prescribed triangulated space

Each disk patch is assigned a vertex whose coordinate is strictly larger
than a fixed positive threshold everywhere on the corresponding image.
The graph is retained inside a union of products of source patches with
closed truncated stars. No convexity of the target stars is assumed.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Tower Metric Function
noncomputable section

variable {V : Type} [Fintype V]

structure StarGraph (K : Tower.Complex V) (f : StandardDisk → ↥K.points) (a : ℝ) (n : ℕ) where
  S : Fin n → Set ℂ
  v : Fin n → V
  pos : 0 < a
  small : ∀ i, S i ⊆ closedBall 0 1
  cover : ∀ z : StandardDisk, ∃ i, z.val ∈ S i
  inside : ∀ z : StandardDisk, ∀ i, z.val ∈ S i → a < (f z).val (v i)
  compactS : ∀ i, IsCompact (S i)
  convexS : ∀ i, Convex ℝ (S i)
  nonempty : ∀ i, (S i).Nonempty

namespace StarGraph

variable {K : Tower.Complex V} {f : StandardDisk → ↥K.points} {a : ℝ} {n : ℕ}
    (L : StarGraph K f a n)

def patch (i : Fin n) : Set ↥K.points := {y | a ≤ y.val (L.v i)}

def block : Set (ℂ × ↥K.points) := ⋃ i, L.S i ×ˢ L.patch i

theorem compactPatch (i) : IsCompact (L.patch i) := by
  letI : CompactSpace ↥K.points := isCompact_iff_compactSpace.mp K.compact
  exact (isClosed_le continuous_const ((continuous_apply (L.v i)).comp continuous_subtype_val)).isCompact

theorem compact : IsCompact L.block :=
  isCompact_iUnion fun i => (L.compactS i).prod (L.compactPatch i)

def graph (z : StandardDisk) : L.block :=
  ⟨(z.val,f z),by
    obtain ⟨i,hi⟩ := L.cover z
    exact mem_iUnion.mpr ⟨i,hi,(L.inside z i hi).le⟩⟩

def base (x : L.block) : StandardDisk :=
  ⟨x.val.1,by
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact L.small i hi.1⟩

theorem graph_cont (cf : Continuous f) : Continuous L.graph :=
  (continuous_subtype_val.prodMk cf).subtype_mk _

theorem base_cont : Continuous L.base := continuous_subtype_val.fst.subtype_mk _

def stage : Stage ↥L.block where
  X := ↥K.points
  f := fun x => x.val.2
  cf := continuous_subtype_val.snd


/-- Sum of the common coordinate weights of two points. -/
def shared (x y : ↥K.points) : ℝ := ∑ u, min (x.val u) (y.val u)

theorem shared_le (x y : ↥K.points) : shared x y ≤ 1 :=
  (Finset.sum_le_sum (s := Finset.univ) fun i _ => min_le_left (x.val i) (y.val i)).trans_eq
    (K.total _ x.property)

theorem common_le (x y : ↥K.points) (u : V) :
    min (x.val u) (y.val u) ≤ shared x y :=
  Finset.single_le_sum (f := fun w => min (x.val w) (y.val w))
    (fun w _ => le_min (K.nonneg _ x.property w) (K.nonneg _ y.property w)) (Finset.mem_univ u)

theorem shared_pos {x y : ↥K.points} {i} (hx : x ∈ L.patch i) (hy : y ∈ L.patch i) :
    0 < shared x y :=
  lt_of_lt_of_le L.pos ((le_min hx hy).trans (common_le x y (L.v i)))

def common (x y : ↥K.points) (u : V) := min (x.val u) (y.val u) / shared x y

theorem common_left (x y : ↥K.points) (u : V) (h : x.val u = 0) :
    common x y u = 0 := by
  rw [common,h,min_eq_left (K.nonneg _ y.property u),zero_div]

theorem common_right (x y : ↥K.points) (u : V) (h : y.val u = 0) :
    common x y u = 0 := by
  rw [common,h,min_eq_right (K.nonneg _ x.property u),zero_div]

def meet (x y : ↥K.points) (pos : 0 < shared x y) : K.points :=
  ⟨common x y,by
    refine K.face _ x.property _ (fun u => ?_) ?_ (common_left x y)
    · exact div_nonneg (le_min (K.nonneg _ x.property u) (K.nonneg _ y.property u)) pos.le
    simp only [common,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ pos.ne'⟩

theorem meet_mem {x y : ↥K.points} (pos : 0 < shared x y)
    {i} (hx : x ∈ L.patch i) (hy : y ∈ L.patch i) : meet x y pos ∈ L.patch i := by
  change a ≤ min (x.val (L.v i)) (y.val (L.v i)) / shared x y
  apply (le_div_iff₀ pos).mpr
  exact (mul_le_of_le_one_right L.pos.le (shared_le _ _)).trans (le_min hx hy)

def line (x y : ↥K.points) (sub : ∀ u, x.val u = 0 → y.val u = 0) (t : I) : K.points :=
  ⟨fun u => (1-t.val) * x.val u + t.val * y.val u,by
    apply K.face _ x.property
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (K.nonneg _ x.property i))
        (mul_nonneg t.property.1 (K.nonneg _ y.property i))
    · simp only [Finset.sum_add_distrib,← Finset.mul_sum,K.total _ x.property,
        K.total _ y.property,mul_one,sub_add_cancel]
    · intro u hu
      simp [sub u hu,hu]⟩

theorem line_mem {x y : ↥K.points} (sub : ∀ u, x.val u = 0 → y.val u = 0)
    {i} (hx : x ∈ L.patch i) (hy : y ∈ L.patch i) (t : I) : line x y sub t ∈ L.patch i := by
  change a ≤ (1-t.val) * x.val (L.v i) + t.val * y.val (L.v i)
  have h := add_le_add (mul_le_mul_of_nonneg_left (show a ≤ x.val (L.v i) from hx)
    (sub_nonneg.mpr t.property.2)) (mul_le_mul_of_nonneg_left (show a ≤ y.val (L.v i) from hy)
      t.property.1)
  rw [← add_mul,sub_add_cancel,one_mul] at h
  exact h

@[simp] theorem line_zero (x y : ↥K.points) (sub : ∀ u, x.val u = 0 → y.val u = 0) :
    line x y sub 0 = x := by ext u; simp [line]

@[simp] theorem line_one (x y : ↥K.points) (sub : ∀ u, x.val u = 0 → y.val u = 0) :
    line x y sub 1 = y := by ext u; simp [line]

theorem continuous_line {X : Type*} [TopologicalSpace X]
    {x y : X → ↥K.points} {t : X → I} (cx : Continuous x) (cy : Continuous y) (ct : Continuous t)
    (sub : ∀ p u, (x p).val u = 0 → (y p).val u = 0) :
    Continuous (fun p => line (x p) (y p) (sub p) (t p)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  exact ((continuous_const.sub ct.subtype_val).mul ((continuous_apply i).comp cx.subtype_val)).add
    (ct.subtype_val.mul ((continuous_apply i).comp cy.subtype_val))

theorem joined {x y : ↥K.points} (i j : Fin n) (hx : x ∈ L.patch i ∩ L.patch j)
    (hy : y ∈ L.patch i ∩ L.patch j) (sub : ∀ u, x.val u = 0 → y.val u = 0) :
    JoinedIn (L.patch i ∩ L.patch j) x y :=
  ⟨⟨⟨line x y sub,continuous_line (continuous_const (y := x)) (continuous_const (y := y))
    continuous_id (fun _ => sub)⟩,line_zero x y sub,line_one x y sub⟩,
    fun t => ⟨L.line_mem sub hx.1 hy.1 t,L.line_mem sub hx.2 hy.2 t⟩⟩

theorem inter_preconnected (i j : Fin n) : IsPreconnected (L.patch i ∩ L.patch j) := by
  rcases (L.patch i ∩ L.patch j).eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h]; exact isPreconnected_empty
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  refine ⟨x,hx,?_⟩
  intro y hy
  have pos := L.shared_pos hx.1 hy.1
  have m : meet x y pos ∈ L.patch i ∩ L.patch j :=
    ⟨L.meet_mem pos hx.1 hy.1,L.meet_mem pos hx.2 hy.2⟩
  exact (L.joined i j hx m (common_left x y)).trans (L.joined i j hy m (common_right x y)).symm


theorem shared_cont {X : Type*} [TopologicalSpace X] {x y : X → ↥K.points}
    (cx : Continuous x) (cy : Continuous y) : Continuous (fun p => shared (x p) (y p)) :=
  continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp cx.subtype_val).min ((continuous_apply i).comp cy.subtype_val))

theorem meet_cont {X : Type*} [TopologicalSpace X] {x y : X → ↥K.points}
    (cx : Continuous x) (cy : Continuous y) (pos : ∀ p, 0 < shared (x p) (y p)) :
    Continuous (fun p => meet (x p) (y p) (pos p)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  exact (((continuous_apply i).comp cx.subtype_val).min
    ((continuous_apply i).comp cy.subtype_val)).div₀ (shared_cont cx cy) (fun p => (pos p).ne')

theorem common_positive (x : L.block) : 0 < shared x.val.2 (f (L.base x)) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
  exact L.shared_pos hi.2 (L.inside (L.base x) i hi.1).le

def mid (x : L.block) : K.points := meet x.val.2 (f (L.base x)) (L.common_positive x)

theorem mid_cont (cf : Continuous f) : Continuous L.mid :=
  meet_cont continuous_subtype_val.snd (cf.comp L.base_cont) L.common_positive

theorem mid_mem (x : L.block) {i} (hi : x.val ∈ L.S i ×ˢ L.patch i) : L.mid x ∈ L.patch i :=
  L.meet_mem (L.common_positive x) hi.2 (L.inside (L.base x) i hi.1).le

def middle (x : L.block) : L.block :=
  ⟨(x.val.1, L.mid x),by
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact mem_iUnion.mpr ⟨i,hi.1,L.mid_mem x hi⟩⟩

theorem middle_cont (cf : Continuous f) : Continuous L.middle :=
  (continuous_subtype_val.fst.prodMk (L.mid_cont cf)).subtype_mk _

/-- Either endpoint can be moved to the common face, remaining in
every truncated star that contains both endpoints. -/
def toward (cf : Continuous f) (u : C(↥L.block,↥L.block))
    (src : ∀ x, u x = x ∨ u x = L.graph (L.base x)) :
    ContinuousMap.Homotopy u (⟨L.middle,L.middle_cont cf⟩ : C(↥L.block,↥L.block)) := by
  have sub (x : L.block) (i) : (u x).val.2.val i = 0 → (L.mid x).val i = 0 := by
    rcases src x with h|h
    · rw [h]
      exact common_left _ _ _
    rw [h]
    exact common_right _ _ _
  let H (p : I × ↥L.block) := (p.2.val.1,line (u p.2).val.2 (L.mid p.2) (sub p.2) p.1)
  have cH : Continuous H :=
    continuous_snd.subtype_val.fst.prodMk
      (continuous_line (u.continuous.comp continuous_snd).subtype_val.snd
        ((L.mid_cont cf).comp continuous_snd) continuous_fst (fun p => sub p.2))
  have mem (p : I × ↥L.block) : H p ∈ L.block := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp p.2.property
    have m : (u p.2).val.2 ∈ L.patch i := by
      rcases src p.2 with h|h
      · rw [h]
        exact hi.2
      rw [h]
      exact (L.inside (L.base p.2) i hi.1).le
    exact mem_iUnion.mpr ⟨i,hi.1,L.line_mem (sub p.2) m (L.mid_mem p.2 hi) p.1⟩
  refine ⟨⟨fun p => ⟨H p,mem p⟩,cH.subtype_mk _⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    change H (0,x) = (u x).val
    simp only [H,line_zero]
    apply Prod.ext
    · rcases src x with h|h <;> rw [h]
      rfl
    rfl
  intro x
  apply Subtype.ext
  change H (1,x) = (x.val.1,L.mid x)
  simp only [H,line_one]

theorem contractible (cf : Continuous f) : ContractibleSpace L.block := by
  letI : ContractibleSpace StandardDisk := disk_contractible
  let b : C(↥L.block,StandardDisk) := ⟨L.base,L.base_cont⟩
  let g : C(StandardDisk,↥L.block) := ⟨L.graph,L.graph_cont cf⟩
  let r := L.toward cf (ContinuousMap.id _) (fun _ => .inl rfl)
  let s := L.toward cf (g.comp b) (fun _ => .inr rfl)
  obtain ⟨p,hp⟩ := ((id_nullhomotopic StandardDisk).comp_right g).comp_left b
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨p,⟨(r.trans s.symm).trans hp.some⟩⟩

theorem exists_of_strict (cf : Continuous f) (ha : 0 < a)
    (h : ∀ y : ↥K.points, ∃ v, a < y.val v) : ∃ n, Nonempty (StarGraph K f a n) := by
  let U (v : V) := {z : StandardDisk | a < (f z).val v}
  have op (v) : IsOpen (U v) :=
    isOpen_lt continuous_const ((continuous_apply v).comp cf.subtype_val)
  have cov : univ ⊆ ⋃ v, U v :=
    fun z _ => mem_iUnion.mpr (h (f z))
  obtain ⟨δ,hδ,hc⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cov
  choose k hk using fun x => hc x (mem_univ x)
  obtain ⟨t,_,ht,balls⟩ := finite_cover_balls_of_compact
    (show IsCompact (univ : Set StandardDisk) from isCompact_univ) (half_pos hδ)
  letI := ht.fintype
  let c (i : Fin (Fintype.card t)) : StandardDisk := ((Fintype.equivFin t).symm i).val
  let S (i) := closedBall (0 : ℂ) 1 ∩ closedBall (c i).val (δ/2)
  have cover (z : StandardDisk) : ∃ i, z.val ∈ S i := by
    obtain ⟨w,hw⟩ := mem_iUnion.mp (balls (mem_univ z))
    obtain ⟨m,hm⟩ := mem_iUnion.mp hw
    refine ⟨Fintype.equivFin t ⟨w,m⟩,z.property,?_⟩
    have same : c (Fintype.equivFin t ⟨w,m⟩) = w := by simp [c]
    rw [same]
    exact (Metric.mem_ball.mp hm).le
  have good (z : StandardDisk) (i) (hi : z.val ∈ S i) : z ∈ U (k (c i)) :=
    hk (c i) (lt_of_le_of_lt (show dist z (c i) ≤ δ/2 from hi.2) (half_lt_self hδ))
  refine ⟨Fintype.card t,⟨⟨S,k ∘ c,ha,fun _ => inter_subset_left, cover, good,?_,?_,?_⟩⟩⟩
  · intro i
    exact (isCompact_closedBall _ _).inter_right isClosed_closedBall
  · intro i
    exact (convex_closedBall _ _).inter (convex_closedBall _ _)
  intro i
  exact ⟨_,(c i).property,mem_closedBall_self (half_pos hδ).le⟩


/-- A finite complex with at most four vertices through each simplex
has a coordinate strictly above any threshold below one quarter. -/
theorem large_coordinate (ha : 0 < a) (hsmall : a < 1/4)
    (hdim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    (x : ↥K.points) : ∃ v, a < x.val v := by
  classical
  let S := Finset.univ.filter fun v => x.val v ≠ 0
  have eq : (↑S : Set V) = {v | x.val v ≠ 0} := by ext; simp [S]
  have count : S.card ≤ 4 := by
    rw [← Set.ncard_coe_finset,eq]
    exact hdim _ x.property
  have mass : ∑ i ∈ S, x.val i = 1 := by
    refine Eq.trans ?_ (K.total _ x.property)
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa [S] using hi)
  by_contra! small
  have c : (S.card : ℝ) ≤ 4 := by exact_mod_cast count
  have low : ∑ i ∈ S, x.val i ≤ ∑ _ ∈ S, a := Finset.sum_le_sum (fun i _ => small i)
  rw [mass,Finset.sum_const,nsmul_eq_mul] at low
  linarith [mul_le_mul_of_nonneg_right c ha.le]

theorem exists_of_three (cf : Continuous f) (ha : 0 < a) (hsmall : a < 1/4)
    (hdim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    ∃ n, Nonempty (StarGraph K f a n) :=
  exists_of_strict cf ha (large_coordinate ha hsmall hdim)

theorem shared_self (x : ↥K.points) : shared x x = 1 := by
  simp only [shared,min_self,K.total _ x.property]

theorem mid_fixed (z : StandardDisk) : L.mid (L.graph z) = f z := by
  apply Subtype.ext
  change common (f z) (f z) = (f z).val
  funext u
  simp [common,shared_self]

theorem toward_fixed (cf : Continuous f) (u : C(↥L.block,↥L.block))
    (src : ∀ x, u x = x ∨ u x = L.graph (L.base x)) (z : StandardDisk) (t : I) :
    L.toward cf u src (t,L.graph z) = L.graph z := by
  have h : u (L.graph z) = L.graph z := (src (L.graph z)).elim id id
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply Subtype.ext
  funext i
  change (1-t.val) * (u (L.graph z)).val.2.val i + t.val * (L.mid (L.graph z)).val i =
    (f z).val i
  rw [h,L.mid_fixed]
  change (1-t.val) * (f z).val i + t.val * (f z).val i = _
  rw [← add_mul,sub_add_cancel,one_mul]

/-- Strong deformation retraction onto the graph, keeping each
original graph point fixed at every time. -/
def thickening (cf : Continuous f) : Thickening StandardDisk ↥L.block := by
  let b : C(↥L.block,StandardDisk) := ⟨L.base,L.base_cont⟩
  let g : C(StandardDisk,↥L.block) := ⟨L.graph,L.graph_cont cf⟩
  let r := L.toward cf (ContinuousMap.id _) (fun _ => .inl rfl)
  let s := L.toward cf (g.comp b) (fun _ => .inr rfl)
  refine ⟨L.graph,((L.graph_cont cf).isClosedEmbedding ?_).isEmbedding,
    (r.trans s.symm).toContinuousMap,fun x => (r.trans s.symm).map_zero_left x,?_,?_⟩
  · intro z w eq
    exact congrArg L.base eq
  · intro x
    exact ⟨L.base x,((r.trans s.symm).map_one_left x).symm⟩
  intro t z
  change (r.trans s.symm) (t,L.graph z) = L.graph z
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact L.toward_fixed cf (ContinuousMap.id _) (fun _ => .inl rfl) z _
  exact L.toward_fixed cf (g.comp b) (fun _ => .inr rfl) z (unitInterval.symm _)

end StarGraph
end
end WeakSakuma
end
