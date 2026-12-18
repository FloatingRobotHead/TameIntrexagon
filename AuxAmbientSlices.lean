module

public import PlanePieces

@[expose] public section

/-!
# The one- and two-active-frame slices after choosing the weights

Adjoin singleton contacts at rational times to the list.  After excluding
three active clocks for this larger list, every frame with two active clocks
has both remaining clocks irrational.  With only one active clock, cutting
at rational times of the other three therefore suffices.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

def withGrid (L : Set (Set Space)) : Set (Set Space) :=
  L ∪ range (fun r : ℚ => {K.curve r})

theorem withGrid_countable {L : Set (Set Space)} (c : L.Countable) :
    (withGrid K L).Countable := c.union (countable_range _)

theorem withGrid_closed {L : Set (Set Space)} (c : ∀ P ∈ L, IsClosed P) :
    ∀ P ∈ withGrid K L, IsClosed P := by
  rintro P (h|⟨r,rfl⟩)
  · exact c P h
  · exact isClosed_singleton

private theorem point_active (t : ℝ) : K.curve t ∈ K.activeImage {K.curve t} := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq isClosed_singleton]
  refine ⟨rfl,?_⟩
  intro h
  obtain ⟨ε,hε,b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨s,hs,he⟩ := exists_between (lt_min hε zero_lt_one)
  have e : t+s ∈ Metric.ball t ε := by
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hs]
    exact he.trans_le (min_le_left _ _)
  exact knot_distinct K (lt_add_of_pos_right t hs)
    (add_lt_add_right (he.trans_le (min_le_right _ _)) t) (show K.curve (t+s) = K.curve t from b e).symm

/-- No three distinct clocks are active for any three members of this list. -/
def SparseClocks (w : ℝ) (L : Set (Set Space)) (T : Set (FrameBase τ)) : Prop :=
  ∀ x ∈ T, ∀ j : Fin 4, ¬ ∀ k, k ≠ j →
    ∃ P ∈ withGrid K L, vertices K w x k ∈ K.activeImage P

private theorem sparse_irrational {L : Set (Set Space)} {T : Set (FrameBase τ)}
    (h : SparseClocks K w L T) {x} (hx : x ∈ T)
    {i j k : Fin 4} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    {P Q} (p : P ∈ withGrid K L) (q : Q ∈ withGrid K L)
    (hi : vertices K w x i ∈ K.activeImage P) (hj : vertices K w x j ∈ K.activeImage Q)
    (r : ℚ) : clock w x k ≠ (r : ℝ) := by
  intro e
  have all : ∀ a b c : Fin 4, a ≠ b → c ≠ a → c ≠ b →
      ∃ d : Fin 4, ∀ u, u ≠ d → u = a ∨ u = b ∨ u = c := by decide
  obtain ⟨d,hd⟩ := all i j k ij ki kj
  apply h x hx d
  intro u hu
  rcases hd u hu with rfl|rfl|rfl
  · exact ⟨P,p,hi⟩
  · exact ⟨Q,q,hj⟩
  refine ⟨{K.curve r}, Or.inr ⟨r,rfl⟩,?_⟩
  rw [← clock_vertices,e]
  exact point_active K _

private theorem fixed_clock {P : Set Space} (c : IsClosed P) (i : Fin 4)
    {T : Set (FrameBase τ)} (h : ∀ x ∈ T, vertices K w x i ∈ K.activeImage P) :
    IsTotallyDisconnected ((fun z => clock w z i) '' T) := by
  intro U sub
  apply K.activeTimes_totallyDisconnected c U
  intro a ha
  obtain ⟨z,hz,rfl⟩ := sub ha
  rw [← K.curve_mem_activeImage_iff,clock_vertices]
  exact h z hz

theorem sparse_two {L : Set (Set Space)} {T : Set (FrameBase τ)}
    (hs : w < 1/2) (h : SparseClocks K w L T)
    (c : ∀ P ∈ L, IsClosed P) {i j : Fin 4} (ij : i ≠ j)
    {P Q} (p : P ∈ withGrid K L) (q : Q ∈ withGrid K L) :
    IsTotallyDisconnected {x ∈ T | vertices K w x i ∈ K.activeImage P ∧
      vertices K w x j ∈ K.activeImage Q} := by
  intro U sub con x hx y hy
  apply clock_injective hs
  funext k
  suffices d : IsTotallyDisconnected ((fun z => clock w z k) '' U) from
    d _ (Subset.refl _) (con.image _ (clock_continuous w k).continuousOn)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  by_cases ki : k = i
  · subst k
    exact fixed_clock K (withGrid_closed K c P p) i fun _ hz => (sub hz).2.1
  by_cases kj : k = j
  · subst k
    exact fixed_clock K (withGrid_closed K c Q q) j fun _ hz => (sub hz).2.2
  apply isTotallyDisconnected_iff_lt.mpr
  intro a _ b _ ab
  obtain ⟨r,ar,rb⟩ := exists_rat_btwn ab
  refine ⟨r,?_,ar,rb⟩
  rintro ⟨z,hz,e⟩
  exact sparse_irrational K h (sub hz).1 ij ki kj p q (sub hz).2.1 (sub hz).2.2 r e

theorem sparse_one {L : Set (Set Space)} {T : Set (FrameBase τ)}
    (hs : w < 1/2) (hc : IsCompact T) (h : SparseClocks K w L T)
    (c : ∀ P ∈ L, IsClosed P) (i : Fin 4) {P} (p : P ∈ withGrid K L) :
    IsCompact {x ∈ T | vertices K w x i ∈ K.activeImage P} ∧
    Cuttable {x ∈ T | vertices K w x i ∈ K.activeImage P} := by
  let S := {x ∈ T | vertices K w x i ∈ K.activeImage P}
  have cs : IsCompact S := hc.inter_right ((K.activeImage_compact P).isClosed.preimage
    ((continuous_apply i).comp (vertices_continuous K w)))
  let J := {k : Fin 4 // i ≠ k}
  letI : Nonempty J := by
    have ex : ∀ a : Fin 4, ∃ b, a ≠ b := by decide
    obtain ⟨k,hk⟩ := ex i
    exact ⟨k,hk⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (J × ℚ)
  let D (u : J × ℚ) := {x ∈ S | clock w x u.1.val = u.2}
  have small (u) : IsCompact (D u) ∧ IsTotallyDisconnected (D u) := by
    refine ⟨cs.inter_right (isClosed_eq (clock_continuous w u.1.val) continuous_const),?_⟩
    intro V sub
    apply sparse_two K hs h c u.1.property p (show {K.curve u.2} ∈ withGrid K L from
      Or.inr ⟨u.2,rfl⟩) V
    intro x hx
    obtain ⟨⟨a,b⟩,e⟩ := sub hx
    refine ⟨a,b,?_⟩
    rw [← clock_vertices,e]
    exact point_active K _
  refine ⟨cs,D ∘ f,fun m => small _,?_⟩
  intro U us miss V vs con x hx y hy
  apply clock_injective hs
  funext k
  suffices d : IsTotallyDisconnected ((fun z => clock w z k) '' U) from
    d _ (image_mono vs) (con.image _ (clock_continuous w k).continuousOn)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  by_cases ik : i = k
  · subst k
    exact fixed_clock K (withGrid_closed K c P p) i fun _ hz => (us hz).2
  apply isTotallyDisconnected_iff_lt.mpr
  intro a _ b _ ab
  obtain ⟨r,ar,rb⟩ := exists_rat_btwn ab
  obtain ⟨m,hm⟩ := hf (⟨k,ik⟩,r)
  refine ⟨r,?_,ar,rb⟩
  rintro ⟨z,hz,e⟩
  apply miss m z hz
  rw [Function.comp_apply,hm]
  exact ⟨us hz,e⟩


/-- A countable family of compact cuttable pieces that enforces the
one-clock and two-clock conclusions on every compact surviving set. -/
theorem sparse_pieces (hs : w < 1/2) (L : Set (Set Space)) (count : L.Countable)
    (closed : ∀ P ∈ L, IsClosed P) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧ (∀ S ∈ C, IsCompact S ∧ Cuttable S) ∧
      ∀ T : Set (FrameBase τ), (∀ x ∈ T, x ∉ ⋃₀ C) → SparseClocks K w L T := by
  obtain ⟨C,cc,small,cover⟩ := mixed_active_pieces (τ := τ) K hs _
    (withGrid_countable K count) (withGrid_closed K closed)
  refine ⟨C,cc,small,?_⟩
  intro T off x hx j h
  have ex (k : Fin 4) : ∃ P ∈ withGrid K L,
      k ≠ j → vertices K w x k ∈ K.activeImage P := by
    by_cases kj : k = j
    · exact ⟨{K.curve (0:ℚ)},Or.inr ⟨0,rfl⟩,fun n => (n kj).elim⟩
    obtain ⟨P,hp,e⟩ := h k kj
    exact ⟨P,hp,fun _ => e⟩
  choose P hp e using ex
  exact off x hx (cover x P hp j e)


/-- Impose the sparse grid simultaneously with any other countable list
of compact cuttable exclusions. The surviving level is itself compact. -/
theorem sparse_weights (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    {r : ℝ} (hr : 0 < r) (L : Set (Set Space)) (count : L.Countable)
    (closed : ∀ P ∈ L, IsClosed P) (B : Set (Set (FrameBase τ))) (cb : B.Countable)
    (small : ∀ S ∈ B, IsCompact S ∧ Cuttable S) :
    ∃ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) ∧
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) ∧
      (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      let T := {x : FrameBase τ | ∀ i, growth K hw hs x i * C i x = r}
      IsCompact T ∧ SparseClocks K w L T ∧ ∀ x ∈ T, x ∉ ⋃₀ B := by
  obtain ⟨A,ca,a,enforce⟩ := sparse_pieces (τ := τ) K hs L count closed
  let S := A ∪ B
  letI : Countable S := (ca.union cb).to_subtype
  obtain ⟨C,c,e,b,f⟩ := avoid_pair K ht hw hs hr (fun u : S => u.val)
    (fun u => u.property.elim (a u.val) (small u.val))
  refine ⟨C,c,e,b,?_⟩
  let T := {x : FrameBase τ | ∀ i, growth K hw hs x i * C i x = r}
  have miss (x) (hx : x ∈ T) (D) (hd : D ∈ S) : x ∉ D := f x hx ⟨D,hd⟩
  refine ⟨?_,enforce T ?_,?_⟩
  · have eq : T = ⋂ i, {x : FrameBase τ | growth K hw hs x i * C i x = r} := by
      ext x
      simp [T]
    change IsCompact T
    rw [eq]
    exact (isClosed_iInter fun i => isClosed_eq
      ((growth_continuous K hw hs i).mul (c i)) continuous_const).isCompact
  · intro x hx h
    obtain ⟨D,hd,hxD⟩ := mem_sUnion.mp h
    exact miss x hx D (Or.inl hd) hxD
  · intro x hx h
    obtain ⟨D,hd,hxD⟩ := mem_sUnion.mp h
    exact miss x hx D (Or.inr hd) hxD

end
end Tame.Ray.Box
