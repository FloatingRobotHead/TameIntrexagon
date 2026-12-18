module
public import FlatLoop
public import CircleNeighbors
public import StarSkeleton
public import TetraStar

/-!
# The marked polygon on a triangulated source disk

The local branches of the marked circle give its valence at every
vertex. Marked edges then form a single cycle in the numbered star
nerve. Closed triangles of this same triangulation carry compatible
simplex charts. These arguments use the source disk alone.
-/
@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Radial
noncomputable section

variable {γ : T → StandardDisk} (D : FlatLoop γ)

/-! ## The local neighbors of the polygon -/
section
open Filter Tower
def neighbor (i j : D.V) : Prop :=
  i ≠ j ∧ ∃ x ∈ range γ, x ∈ D.star i ∧ x ∈ D.star j

theorem neighbor_symm {i j : D.V} (h : D.neighbor i j) : D.neighbor j i := by
  obtain ⟨n,x,hx,hi,hj⟩ := h
  exact ⟨n.symm,x,hx,hj,hi⟩

def curveCoord (s : T) := (D.e.symm (γ s)).val

theorem curveCoord_embedding (em : IsClosedEmbedding γ) : IsEmbedding D.curveCoord :=
  IsEmbedding.subtypeVal.comp (D.e.symm.isEmbedding.comp em.isEmbedding)

theorem curveCoord_mem (s : T) : D.curveCoord s ∈ D.K.points :=
  (D.e.symm (γ s)).property

theorem curveCoord_small (s : T) : ({i | D.curveCoord s i ≠ 0} : Set D.V).ncard ≤ 2 :=
  D.mdim (D.e.symm (γ s)) (by rw [D.e.apply_symm_apply]; exact mem_range_self _)

theorem curve_face (s : T) (u : D.V → ℝ) (nn : ∀ i, 0 ≤ u i) (total : ∑ i, u i = 1)
    (sub : ∀ i, D.curveCoord s i = 0 → u i = 0) : ∃ t, D.curveCoord t = u := by
  let y : ↥D.K.points := ⟨u,D.K.face _ (D.curveCoord_mem s) u nn total sub⟩
  obtain ⟨W,hw⟩ := D.marked
  have supp := (hw (D.e.symm (γ s))).mp (by rw [D.e.apply_symm_apply]; exact mem_range_self _)
  obtain ⟨t,e⟩ := (hw y).mpr fun i hi => supp i (mt (sub i) hi)
  refine ⟨t,?_⟩
  unfold curveCoord
  rw [e,D.e.symm_apply_apply]

theorem curve_vertex (i : D.V) (mem : (D.star i ∩ range γ).Nonempty) :
    ∃ s, D.curveCoord s i = 1 ∧ ∀ j, j ≠ i → D.curveCoord s j = 0 := by
  classical
  obtain ⟨_,hx,t,rfl⟩ := mem
  have p : 0 < D.curveCoord t i := hx
  let u : D.V → ℝ := fun j => if j = i then 1 else 0
  have sub (j) (h : D.curveCoord t j = 0) : u j = 0 :=
    if_neg (fun e : j = i => p.ne' (e ▸ h))
  obtain ⟨s,e⟩ := D.curve_face t u (fun j => by unfold u; split <;> norm_num)
    (by simp [u]) sub
  exact ⟨s,by rw [e]; exact if_pos rfl,fun j n => by rw [e]; exact if_neg n⟩

theorem neighbor_iff_near (em : IsClosedEmbedding γ) {i : D.V} {s : T}
    (off : ∀ k, k ≠ i → D.curveCoord s k = 0) (j : D.V) :
    D.neighbor i j ↔ ∀ W ∈ 𝓝 s, ∃ t ∈ W, j ≠ i ∧
      0 < D.curveCoord t i ∧ 0 < D.curveCoord t j := by
  constructor
  · rintro ⟨n,_,⟨z,rfl⟩,hi,hj⟩ W hw
    have pi : 0 < D.curveCoord z i := hi
    have pj : 0 < D.curveCoord z j := hj
    rw [(D.curveCoord_embedding em).isInducing.nhds_eq_comap,mem_comap] at hw
    obtain ⟨U,hu,sub⟩ := hw
    let y (a : ℝ) := (1-a) • D.curveCoord s + a • D.curveCoord z
    have c : Continuous y :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have near : ∀ᶠ a : ℝ in 𝓝[>] 0, y a ∈ U :=
      c.continuousWithinAt (by simpa [y] using hu)
    have lo : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    have up : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 := (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨a,ha,l,r⟩ := (near.and (lo.and up)).exists
    have left (k) := mul_nonneg (sub_nonneg.mpr r.le) (D.K.nonneg _ (D.curveCoord_mem s) k)
    have nn (k) : 0 ≤ y a k :=
      add_nonneg (left k) (mul_nonneg l.le (D.K.nonneg _ (D.curveCoord_mem z) k))
    have tot : ∑ k, y a k = 1 := by
      simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,D.K.total _ (D.curveCoord_mem s),D.K.total _ (D.curveCoord_mem z)]
      ring
    have supp (k) (h : D.curveCoord z k = 0) : y a k = 0 := by
      have ne : k ≠ i := fun e => pi.ne' (e ▸ h)
      simp [y,h,off _ ne]
    obtain ⟨t,e⟩ := D.curve_face z (y a) nn tot supp
    refine ⟨t,sub (show D.curveCoord t ∈ U from e.symm ▸ ha),n.symm,?_⟩
    rw [e]
    exact ⟨add_pos_of_nonneg_of_pos (left i) (mul_pos l pi),
      add_pos_of_nonneg_of_pos (left j) (mul_pos l pj)⟩
  intro h
  obtain ⟨t,_,n,hi,hj⟩ := h univ univ_mem
  exact ⟨n.symm,γ t,mem_range_self _,hi,hj⟩

theorem valence
    (em : IsClosedEmbedding γ) (i : D.V) (mem : (D.star i ∩ range γ).Nonempty) :
    ∃ a b : D.V, a ≠ b ∧ ∀ j, D.neighbor i j ↔ j = a ∨ j = b := by
  obtain ⟨s,one,off⟩ := D.curve_vertex i mem
  have e := D.curveCoord_embedding em
  obtain ⟨a,b,ne,localBranches⟩ := circle_neighbors D.curveCoord e.continuous e.injective
    (fun t => D.K.nonneg _ (D.curveCoord_mem t)) (fun t => D.K.total _ (D.curveCoord_mem t))
    D.curveCoord_small i s one
  exact ⟨a,b,ne,fun j => (D.neighbor_iff_near em off j).trans (localBranches j)⟩

end

/-! ## Degree on the numbered star nerve -/
section
variable (S : Terminal.Skeleton) (e : Fin S.v ≃ D.V)

open scoped Classical in
def curveEdges : Finset (Fin S.e) :=
  Finset.univ.filter fun i => ∃ x ∈ range γ,
    x ∈ D.star (e (S.left i)) ∧ x ∈ D.star (e (S.right i))

theorem mem_curveEdges (i : Fin S.e) :
    i ∈ D.curveEdges S e ↔ ∃ x ∈ range γ,
      x ∈ D.star (e (S.left i)) ∧ x ∈ D.star (e (S.right i)) := by
  simp [curveEdges]

variable (nerve : S.Nerve (D.star ∘ e))
    (valence : ∀ i, (D.star i ∩ range γ).Nonempty → ∃ a b : D.V, a ≠ b ∧ ∀ j,
      (i ≠ j ∧ ∃ x ∈ range γ, x ∈ D.star i ∧ x ∈ D.star j) ↔ j = a ∨ j = b)
include nerve valence

theorem edge_degree_at (v : Fin S.v) (meet : (D.star (e v) ∩ range γ).Nonempty) :
    ((D.curveEdges S e).filter (fun i => S.left i = v ∨ S.right i = v)).card = 2 := by
  classical
  obtain ⟨a,b,ne,ab⟩ := valence _ meet
  let other (i : Fin S.e) := if S.left i = v then S.right i else S.left i
  have ends (i) (hi : S.left i = v ∨ S.right i = v) : S.Ends i v (other i) := by
    by_cases l : S.left i = v
    · exact Or.inl ⟨l,(if_pos l).symm⟩
    exact Or.inr ⟨(if_neg l).symm,hi.resolve_left l⟩
  refine Eq.trans ?_ (Finset.card_pair ne)
  apply Finset.card_bij (fun i _ => e (other i))
  · intro i hi
    obtain ⟨h,hv⟩ := Finset.mem_filter.mp hi
    obtain ⟨x,hx,hl,hr⟩ := (D.mem_curveEdges S e i).mp h
    simp only [Finset.mem_insert,Finset.mem_singleton]
    apply (ab _).mp
    rcases ends i hv with ⟨l,r⟩ | ⟨l,r⟩
    · rw [← l,← r]
      exact ⟨e.injective.ne (nerve.distinct i),x,hx,hl,hr⟩
    rw [← l,← r]
    exact ⟨e.injective.ne (nerve.distinct i).symm,x,hx,hr,hl⟩
  · intro i hi j hj eq
    have t := ends i (Finset.mem_filter.mp hi).2
    rw [e.injective eq] at t
    exact nerve.unique t (ends j (Finset.mem_filter.mp hj).2)
  intro j hj
  obtain ⟨w,rfl⟩ := e.surjective j
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  obtain ⟨diff,x,hx,hv,hw⟩ := (ab _).mpr hj
  have vw : v ≠ w := fun h => diff (congrArg e h)
  obtain ⟨i,hi⟩ := ((nerve.pairs v w).mp ⟨x,hv,hw⟩).resolve_left vw
  rcases hi with ⟨l,r⟩ | ⟨l,r⟩
  · refine ⟨i,Finset.mem_filter.mpr ⟨(D.mem_curveEdges S e i).mpr ?_,Or.inl l⟩,?_⟩
    · rw [l,r]
      exact ⟨x,hx,hv,hw⟩
    simp [other,l,r]
  refine ⟨i,Finset.mem_filter.mpr ⟨(D.mem_curveEdges S e i).mpr ?_,Or.inr r⟩,?_⟩
  · rw [l,r]
    exact ⟨x,hx,hw,hv⟩
  simp [other,l,vw.symm]

theorem edge_degree : ∀ v,
    ((D.curveEdges S e).filter (fun i => S.left i = v ∨ S.right i = v)).card = 0 ∨
    ((D.curveEdges S e).filter (fun i => S.left i = v ∨ S.right i = v)).card = 2 := by
  intro v
  by_cases meet : (D.star (e v) ∩ range γ).Nonempty
  · exact Or.inr (D.edge_degree_at S e nerve valence v meet)
  left
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨h,hv⟩ := Finset.mem_filter.mp hi
  obtain ⟨x,hx,hl,hr⟩ := (D.mem_curveEdges S e i).mp h
  apply meet
  refine ⟨x,?_,hx⟩
  rcases hv with rfl | rfl
  · exact hl
  exact hr

theorem curveEdges_nonempty : (D.curveEdges S e).Nonempty := by
  obtain ⟨i,hi⟩ := D.K.star_exists D.e (γ 0)
  obtain ⟨v,rfl⟩ := e.surjective i
  have deg := D.edge_degree_at S e nerve valence v ⟨γ 0,hi,mem_range_self _⟩
  exact (Finset.card_pos.mp (deg.symm ▸ (by decide : 0 < (2 : ℕ)))).mono
    (Finset.filter_subset _ _)

end

/-! ## Closed edges trace the entire curve -/
section
variable (S : Terminal.Skeleton) (e : Fin S.v ≃ D.V)

def traceEdge (i : Fin S.e) : Set StandardDisk :=
  {x | ∀ v, (D.e.symm x).val v ≠ 0 → v = e (S.left i) ∨ v = e (S.right i)}

theorem trace_subset {i : Fin S.e} (hi : i ∈ D.curveEdges S e) :
    D.traceEdge S e i ⊆ range γ := by
  obtain ⟨y,hy,l,r⟩ := (D.mem_curveEdges S e i).mp hi
  obtain ⟨W,hw⟩ := D.marked
  have supp := (hw (D.e.symm y)).mp (by rwa [D.e.apply_symm_apply])
  intro x hx
  rw [← D.e.apply_symm_apply x,hw]
  intro v hv
  rcases hx v hv with a|a
  · rw [a]
    exact supp _ (show 0 < (D.e.symm y).val (e (S.left i)) from l).ne'
  rw [a]
  exact supp _ (show 0 < (D.e.symm y).val (e (S.right i)) from r).ne'

theorem edge_trace (nerve : S.Nerve (D.star ∘ e)) (em : IsClosedEmbedding γ) :
    range γ = ⋃ i ∈ D.curveEdges S e, D.traceEdge S e i := by
  refine subset_antisymm ?_ (iUnion₂_subset fun _ hi => D.trace_subset S e hi)
  rintro _ ⟨s,rfl⟩
  obtain ⟨v,hv⟩ := D.K.star_exists D.e (γ s)
  obtain ⟨a,rfl⟩ := e.surjective v
  have pa : 0 < D.curveCoord s (e a) := hv
  by_cases sec : ∃ b, b ≠ a ∧ 0 < D.curveCoord s (e b)
  · obtain ⟨b,ne,pb⟩ := sec
    have cover (v) (p : D.curveCoord s v ≠ 0) : v = e a ∨ v = e b := by
      have z := (circle_coords D.curveCoord (fun t => D.K.total _ (D.curveCoord_mem t))
        D.curveCoord_small (e.injective.ne ne) pa pb).2
      exact or_iff_not_imp_left.mpr fun va => by_contra fun vb => p (z _ va vb)
    obtain ⟨i,h⟩ := ((nerve.pairs a b).mp ⟨γ s,pa,pb⟩).resolve_left ne.symm
    refine mem_iUnion₂.mpr ⟨i,?_,?_⟩
    · apply (D.mem_curveEdges S e i).mpr
      rcases h with ⟨l,r⟩|⟨l,r⟩
      · rw [l,r]
        exact ⟨_,mem_range_self s,pa,pb⟩
      rw [l,r]
      exact ⟨_,mem_range_self s,pb,pa⟩
    intro v p
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
      exact cover v p
    rw [l,r]
    exact (cover v p).symm
  have degree := D.edge_degree_at S e nerve (D.valence em) a ⟨γ s,hv,mem_range_self s⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (degree.symm ▸ (by decide : 0 < (2:ℕ)))
  obtain ⟨m,touch⟩ := Finset.mem_filter.mp hi
  refine mem_iUnion₂.mpr ⟨i,m,?_⟩
  intro v p
  obtain ⟨b,rfl⟩ := e.surjective v
  have eq : b = a := by_contra fun n =>
    sec ⟨b,n,lt_of_le_of_ne (D.K.nonneg _ (D.curveCoord_mem s) _) (Ne.symm p)⟩
  exact touch.imp (fun l => congrArg e (eq.trans l.symm)) (fun r => congrArg e (eq.trans r.symm))

end

/-! ## Simplicity of the mod-two cycle -/
section
variable (S : Terminal.Skeleton) (e : Fin S.v ≃ D.V)

theorem trace_closed (i : Fin S.e) : IsClosed (D.traceEdge S e i) := by
  let U := {v : D.V | v ≠ e (S.left i) ∧ v ≠ e (S.right i)}
  have eq : D.traceEdge S e i = ⋂ v ∈ U, {x | (D.e.symm x).val v = 0} := by
    ext x
    constructor
    · intro h
      exact mem_iInter₂.mpr fun v hv => by_contra fun n =>
        (h v n).elim hv.1 hv.2
    intro h v hv
    exact or_iff_not_imp_left.mpr fun l => by_contra fun r =>
      hv (mem_iInter₂.mp h v ⟨l,r⟩)
  rw [eq]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp D.e.symm.continuous.subtype_val) continuous_const

theorem trace_hit {i : Fin S.e} (hi : i ∈ D.curveEdges S e) :
    (range γ ∩ D.traceEdge S e i).Nonempty := by
  obtain ⟨x,hx,l,_⟩ := (D.mem_curveEdges S e i).mp hi
  obtain ⟨s,_,off⟩ := D.curve_vertex _ ⟨x,l,hx⟩
  exact ⟨γ s,mem_range_self _,fun v hv =>
    Or.inl (by_contra fun ne => hv (off v ne))⟩

theorem edge_partition (nerve : S.Nerve (D.star ∘ e)) (em : IsClosedEmbedding γ)
    {A : Finset (Fin S.e)} (ne : A.Nonempty) (strict : A ⊂ D.curveEdges S e) :
    ∃ v, (A.filter (fun i => S.left i = v ∨ S.right i = v)).card = 1 := by
  let B := D.curveEdges S e \ A
  let trace (C : Finset (Fin S.e)) := ⋃ i ∈ C, D.traceEdge S e i
  have closed (C) : IsClosed (trace C) := isClosed_biUnion_finset fun i _ => D.trace_closed S e i
  have cover : range γ ⊆ trace A ∪ trace B := by
    rw [D.edge_trace S e nerve em]
    refine iUnion₂_subset fun i hi x hx => ?_
    by_cases h : i ∈ A
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,h,hx⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,h⟩,hx⟩)
  have meetA : (range γ ∩ trace A).Nonempty := by
    obtain ⟨i,hi⟩ := ne
    obtain ⟨x,hx,hit⟩ := D.trace_hit S e (strict.1 hi)
    exact ⟨x,hx,mem_iUnion₂.mpr ⟨i,hi,hit⟩⟩
  have meetB : (range γ ∩ trace B).Nonempty := by
    obtain ⟨j,hj,nj⟩ := Finset.exists_of_ssubset strict
    obtain ⟨x,hx,hit⟩ := D.trace_hit S e hj
    exact ⟨x,hx,mem_iUnion₂.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hj,nj⟩,hit⟩⟩
  obtain ⟨x,_,a,b⟩ := isPreconnected_closed_iff.mp (isPreconnected_range em.continuous)
    _ _ (closed A) (closed B) cover meetA meetB
  obtain ⟨i,ai,u⟩ := mem_iUnion₂.mp a
  obtain ⟨j,bj,w⟩ := mem_iUnion₂.mp b
  obtain ⟨mj,nj⟩ := Finset.mem_sdiff.mp bj
  obtain ⟨v,hv⟩ := D.K.star_exists D.e x
  obtain ⟨k,rfl⟩ := e.surjective v
  have p : (D.e.symm x).val (e k) ≠ 0 := (show 0 < (D.e.symm x).val (e k) from hv).ne'
  let inc (a) := S.left a = k ∨ S.right a = k
  have left : inc i := (u (e k) p).imp (fun eq => e.injective eq.symm) (fun eq => e.injective eq.symm)
  have right : inc j := (w (e k) p).imp (fun eq => e.injective eq.symm) (fun eq => e.injective eq.symm)
  refine ⟨k,?_⟩
  have pos : 0 < (A.filter inc).card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨ai,left⟩⟩
  have lt : (A.filter inc).card < ((D.curveEdges S e).filter inc).card := by
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (Finset.filter_subset_filter inc strict.1)).mpr
      ⟨j,Finset.mem_filter.mpr ⟨mj,right⟩,fun h => nj (Finset.mem_filter.mp h).1⟩
  have degree := D.edge_degree S e nerve (D.valence em) k
  unfold inc at pos lt
  omega

theorem simple_cycle (nerve : S.Nerve (D.star ∘ e)) (em : IsClosedEmbedding γ)
    {A : Finset (Fin S.e)} (sub : A ⊆ D.curveEdges S e)
    (ev : ∀ v, Even (A.filter (fun i => S.left i = v ∨ S.right i = v)).card) :
    A = ∅ ∨ A = D.curveEdges S e := by
  refine or_iff_not_imp_left.mpr fun ne => by_contra fun h => ?_
  obtain ⟨v,one⟩ := D.edge_partition S e nerve em (Finset.nonempty_iff_ne_empty.mpr ne)
    (Finset.ssubset_iff_subset_ne.mpr ⟨sub,h⟩)
  have bad := Nat.even_iff.mp (ev v)
  rw [one] at bad
  exact (by decide : 1 % 2 ≠ (0 : ℕ)) bad

end

/-! ## Barycentric charts for closed triangles -/
section
open Terminal
def mark (x : StandardDisk) : Set D.V := {i | x ∈ D.star i}

theorem mark_nonempty (x : StandardDisk) : (D.mark x).Nonempty := D.K.star_exists D.e x

theorem star_chart [DecidableEq D.V] (t : Overlap D.star 3) {a b c : D.V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : t.val = {a,b,c}) :
    Nonempty (Simplicial.Chart D.mark a b c) := by
  obtain ⟨x,hx⟩ := t.property.2
  let u (w : Simplex) (i : D.V) :=
    (if i = a then 1 - (w.val.1 + w.val.2) else 0) +
    (if i = b then w.val.1 else 0) + (if i = c then w.val.2 else 0)
  have outside (w : Simplex) (i : D.V) (h : i ∉ ({a,b,c} : Set D.V)) : u w i = 0 := by
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
    simp [u,h.1,h.2.1,h.2.2]
  have mem (w : Simplex) : u w ∈ D.K.points := by
    apply D.K.face _ (D.e.symm x).property
    · intro i
      obtain ⟨m,n,k⟩ := w.property
      unfold u
      split <;> split <;> split <;> linarith
    · simp [u,Finset.sum_add_distrib]
      ring
    intro i h
    apply outside
    intro hi
    exact ((D.in_star_iff x i).mp (hx i (by simpa [eq] using hi))) h
  let g : Simplex → ↥D.K.points := fun w => ⟨u w,mem w⟩
  have cont : Continuous g := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    simp only [u]
    split <;> split <;> split <;> fun_prop
  have wa (w : Simplex) : u w a = 1 - (w.val.1 + w.val.2) := by simp [u,ab,ac]
  have wb (w : Simplex) : u w b = w.val.1 := by simp [u,ab.symm,bc]
  have wc (w : Simplex) : u w c = w.val.2 := by simp [u,ac.symm,bc.symm]
  have inject : Injective g := by
    intro w z h
    have k : u w = u z := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (by rw [← wb,k,wb]) (by rw [← wc,k,wc]))
  letI : CompactSpace Simplex := isCompact_univ_iff.mp (HalfSquare.tri_right.surjective.range_eq ▸
    isCompact_range HalfSquare.tri_cont)
  let map := D.e ∘ g
  have emb : IsEmbedding map := D.e.isEmbedding.comp (cont.isClosedEmbedding inject).isEmbedding
  have label (w : Simplex) (i : D.V) :
      i ∈ D.mark (map w) ↔
        (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨ (i = b ∧ w.val.1 ≠ 0) ∨
          (i = c ∧ w.val.2 ≠ 0) := by
    change D.e (g w) ∈ D.star i ↔ _
    rw [D.in_star_iff,D.e.symm_apply_apply]
    change u w i ≠ 0 ↔ _
    by_cases ia : i = a
    · subst i
      rw [wa,ne_eq,sub_eq_zero,eq_comm]
      simp [ab,ac]
    by_cases ib : i = b
    · subst i
      simp [wb,ab.symm,bc]
    by_cases ic : i = c
    · subst i
      simp [wc,ac.symm,bc.symm]
    simp [u,ia,ib,ic]
  refine ⟨⟨ab,ac,bc,map,emb,?_,label⟩⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w,rfl⟩
    refine ⟨D.mark_nonempty _,fun i hi => ?_⟩
    exact ((label w i).mp hi).imp And.left (fun h => h.imp And.left And.left)
  intro y hy
  have sub : D.mark y ⊆ {a,b,c} := hy.2
  let z := D.e.symm y
  have out (i : D.V) (h : i ∉ ({a,b,c} : Set D.V)) : z.val i = 0 :=
    by_contra fun ne => h (sub ((D.in_star_iff y i).mpr ne))
  have sum : z.val a + (z.val b + z.val c) = 1 := by
    have e : ∑ i ∈ ({a,b,c} : Finset D.V), z.val i = 1 :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ h => out i (by simpa using h))).trans
        (D.K.total _ z.property)
    simpa [ab,ac,bc] using e
  have nn := D.K.nonneg _ z.property
  let w : Simplex := ⟨(z.val b,z.val c),nn b,nn c,by
    change z.val b + z.val c ≤ 1
    linarith [nn a]⟩
  have val : g w = z := by
    apply Subtype.ext
    funext i
    change u w i = z.val i
    by_cases ia : i = a
    · rw [ia,wa]
      change 1 - (z.val b + z.val c) = z.val a
      linarith
    by_cases ib : i = b
    · rw [ib,wb]
    by_cases ic : i = c
    · rw [ic,wc]
    have miss : i ∉ ({a,b,c} : Set D.V) := by simp [ia,ib,ic]
    rw [outside _ _ miss,out _ miss]
  exact ⟨w,(congrArg D.e val).trans (D.e.apply_symm_apply y)⟩

end

end
end WeakSakuma.FlatLoop
end
