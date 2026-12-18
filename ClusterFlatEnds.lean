module

public import ClusterIndices

@[expose] public section

/-!
# Planar intervals adjacent to active frame endpoints

Lifts of the active points of either section range over a finite set.
Hence a retained frame contact is eventually stationary, even when the
short interval adjacent to that contact shrinks to length zero.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a : ℝ} (c : A.Cluster m n E a (-a))

private theorem active (i : Fin 6) (hi : i = c.i ∨ i = c.j) (k : ℕ) :
    K.curve (A.clock6 (c.z (c.φ k)) (modelToCyclic i)) ∈ K.activeImage A.P := by
  obtain ⟨inside,_,si,sj⟩ := c.signed k
  have on := ((A.pin.universal _ E).1 (c.z (c.φ k)) inside).1
  rcases hi with rfl|rfl
  · exact side_active (listed_closed A.pin.listed) E (on _) si
  · exact side_active (listed_closed A.pin.listed) E (on _) sj

private theorem section_plane {S : Set Space} (hs : SectionInterval K A.P S) :
    S ⊆ A.P := by
  obtain ⟨t,_,_,e,_⟩ := hs
  rw [e]
  exact (connectedComponentIn_subset _ _).trans inter_subset_right

private theorem fixed_endpoint {S : Set Space} (hs : SectionInterval K A.P S)
    {s : ℕ → ℝ} {x : ℝ} (lim : Tendsto s atTop (𝓝 x))
    (mem : ∀ᶠ k in atTop, s k ∈ Icc (0:ℝ) 3 ∧ K.curve (s k) ∈ S ∩ K.activeImage A.P) :
    ∀ᶠ k in atTop, s k = x := by
  have closed := ((section_times_finite A.pin.listed hs).diff (t := {x})).isClosed
  have out := lim.eventually (closed.isOpen_compl.mem_nhds
    (show x ∉ _ from fun h => h.2 rfl))
  filter_upwards [mem,out] with k h ho
  exact by_contra fun e => ho ⟨h,e⟩

variable (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k))))
include ht

private theorem edge_interval (i : Fin 6) (hi : i = c.i ∨ i = c.j) (u : Bool) (last : Bool)
    (index : modelToCyclic i = if u then (if last then 4 else 3) else (if last then 1 else 0)) :
    ∃ y : ℝ, (if last then y < c.t (modelToCyclic i) else c.t (modelToCyclic i) < y) ∧
      ∀ x ∈ uIcc y (c.t (modelToCyclic i)), E.H (K.curve x) = E.d := by
  let S := if u then A.J else A.I
  have hs : SectionInterval K A.P S := by
    unfold S
    split
    · exact A.pin.right
    exact A.pin.left
  let t := fun k => A.clock6 (c.z (c.φ k)) (modelToCyclic i)
  let left := fun k => start (c.z (c.φ k)).val.1 u
  let right := fun k => left k + gap (A.test m n (c.φ k)).w (c.z (c.φ k)).val.1 u
  have eq (k) : t k = if last then right k else left k := by
    unfold t
    rw [index]
    cases u <;> cases last <;> rfl
  have bounds (k) : 0 ≤ left k ∧ left k < right k ∧ right k ≤ 3 := by
    let D := A.test m n (c.φ k)
    obtain ⟨lo,up⟩ := start_mem D.ht (c.z (c.φ k)).val.1 u
    obtain ⟨gl,gu⟩ := gap_mem D.hs (c.z (c.φ k)).val.1 u
    exact ⟨lo,lt_add_of_pos_right _ (D.hw.trans_le gl),by
      exact (add_le_add up (gu.trans (sub_le_self _ D.hw.le))).trans (by norm_num)⟩
  have arc : ∀ᶠ k in atTop, ∀ x ∈ Icc (left k) (right k), K.curve x ∈ S := by
    filter_upwards [ht] with k hk
    exact (hk _ (c.signed k).1).1 u
  have fixed : ∀ᶠ k in atTop, t k = c.t (modelToCyclic i) := by
    apply fixed_endpoint hs (c.time_limit _)
    filter_upwards [arc] with k hk
    obtain ⟨l,g,r⟩ := bounds k
    have inside : t k ∈ Icc (left k) (right k) := by
      rw [eq]; split
      · exact right_mem_Icc.mpr g.le
      exact left_mem_Icc.mpr g.le
    exact ⟨⟨l.trans inside.1,inside.2.trans r⟩,hk _ inside,c.active i hi k⟩
  obtain ⟨k,ek,hk⟩ := (fixed.and arc).exists
  rw [← ek,eq]
  have flat (x) (hx : x ∈ Icc (left k) (right k)) : E.H (K.curve x) = E.d := by
    have h := section_plane hs (hk x hx)
    rw [E.plane] at h
    exact h
  have gap := (bounds k).2.1
  split
  · exact ⟨left k,gap,by rw [uIcc_of_le gap.le]; exact flat⟩
  exact ⟨right k,gap,by rw [uIcc_of_ge gap.le]; exact flat⟩

abbrev forward : Prop := A.factor c.t (c.r false) < A.factor c.t (c.r true)

def firstLabel : Fin 6 := if c.forward then c.i else c.j.rev

def lastLabel : Fin 6 := if c.forward then c.j else c.i.rev

def orientation : ℝ := if c.forward then a else -a

/-- The inward front endpoint has planar points just before it in the
traversal of the pentagon. -/
theorem front_extension (used : 1 = c.firstLabel ∨ 1 = c.lastLabel) :
    ∃ y : ℝ, c.armTimes 0 ∈ uIoo y (c.armTimes 2) ∧
      ∀ x ∈ uIcc y (c.armTimes 0), E.H (K.curve x) = E.d := by
  have h := c.order
  by_cases dir : c.forward
  · simp only [firstLabel,lastLabel,if_pos dir] at used
    obtain ⟨y,hy,flat⟩ := c.edge_interval ht 1 used false true rfl
    change y < c.t 1 at hy
    change ∀ x ∈ uIcc y (c.t 1), E.H (K.curve x) = E.d at flat
    rw [c.collapse] at hy flat
    rw [armTimes,if_pos dir]
    exact ⟨y,mem_uIoo_of_lt hy (h.1.trans h.2.1),flat⟩
  simp only [firstLabel,lastLabel,if_neg dir] at used
  have hit : 4 = c.i ∨ 4 = c.j :=
    (by decide : ∀ i j : Fin 6, (1 = j.rev ∨ 1 = i.rev) → 4 = i ∨ 4 = j) _ _ used
  obtain ⟨y,hy,flat⟩ := c.edge_interval ht 4 hit false false rfl
  change c.t 0 < y at hy
  rw [armTimes,if_neg dir]
  have lt : c.t 4 - 1 < c.t 0 := sub_lt_iff_lt_add.mpr (h.2.2.2.1.trans_lt h.2.2.2.2)
  exact ⟨y,mem_uIoo_of_gt lt hy,flat⟩

/-- The first rear endpoint has planar points just after it in the
traversal of the pentagon. -/
theorem rear_extension (used : 3 = c.firstLabel ∨ 3 = c.lastLabel) :
    ∃ y : ℝ, c.armTimes 2 ∈ uIoo y (c.armTimes 0) ∧
      ∀ x ∈ uIcc y (c.armTimes 2), E.H (K.curve x) = E.d := by
  have h := c.order
  by_cases dir : c.forward
  · simp only [firstLabel,lastLabel,if_pos dir] at used
    obtain ⟨y,hy,flat⟩ := c.edge_interval ht 3 used true false rfl
    change c.t 3 < y at hy
    rw [armTimes,if_pos dir]
    exact ⟨y,mem_uIoo_of_gt (h.1.trans h.2.1) hy,flat⟩
  simp only [firstLabel,lastLabel,if_neg dir] at used
  have hit : 2 = c.i ∨ 2 = c.j :=
    (by decide : ∀ i j : Fin 6, (3 = j.rev ∨ 3 = i.rev) → 2 = i ∨ 2 = j) _ _ used
  obtain ⟨y,hy,flat⟩ := c.edge_interval ht 2 hit true true rfl
  change y < c.t 4 at hy
  change ∀ x ∈ uIcc y (c.t 4), E.H (K.curve x) = E.d at flat
  rw [armTimes,if_neg dir]
  have lt : c.t 4 - 1 < c.t 0 := sub_lt_iff_lt_add.mpr (h.2.2.2.1.trans_lt h.2.2.2.2)
  refine ⟨y-1,mem_uIoo_of_lt (sub_lt_sub_right hy 1) lt,?_⟩
  change ∀ x ∈ uIcc (y-1) (c.t 4-1), E.H (K.curve x) = E.d
  rw [uIcc_of_le (sub_le_sub_right hy.le 1)]
  rw [uIcc_of_le hy.le] at flat
  intro x hx
  rw [← K.periodic x]
  exact flat _ ⟨by linarith [hx.1],by linarith [hx.2]⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
