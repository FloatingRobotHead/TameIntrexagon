module

public import HitDefs

@[expose] public section

/-! Choose one red change on all the two-active sets and the cuts of the
one-active sets. On each one-active set, frames admitting a red hit now
form a compact totally disconnected set. A single blue change handles
those sets and all the two-active sets simultaneously. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

structure SparseHits (K : Knot) {τ : ℝ} (w : ℝ) (x : FrameBase τ)
    (P : Set Space) (R B : Prop) : Prop where
  frames : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    vertices K w x i ∈ K.activeImage P → vertices K w x j ∈ K.activeImage P →
    vertices K w x k ∉ K.activeImage P
  single : ∀ i j, i ≠ j → vertices K w x i ∈ K.activeImage P →
    vertices K w x j ∈ K.activeImage P → ¬ R ∧ ¬ B
  both : ∀ i, vertices K w x i ∈ K.activeImage P → R → ¬ B

def SparseSix (K : Knot) (t : Fin 6 → ℝ) (P : Set Space) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    K.curve (t i) ∈ K.activeImage P → K.curve (t j) ∈ K.activeImage P →
    K.curve (t k) ∉ K.activeImage P

private theorem fewer {A : Fin 6 → Prop} (u v : Fin 6)
    (covered : ∀ i, A i → i = u ∨ i = v) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A i → A j → ¬ A k := by
  intro i j k ij ik jk hi hj hk
  rcases covered i hi with e|e <;> rcases covered j hj with f|f <;>
    rcases covered k hk with g|g <;> first | exact ij (e.trans f.symm) | exact ik (e.trans g.symm) |
      exact jk (f.trans g.symm)

theorem SparseHits.on_six {K : Knot} {τ w : ℝ} {x : FrameBase τ} {P : Set Space} {R B : Prop}
    (h : SparseHits K w x P R B) (hw : 0 < w) (hs : w < 1/2) (a b : Time)
    (red : K.curve (orderedTimes hw hs x a b 2) ∈ K.activeImage P → R)
    (blue : K.curve (orderedTimes hw hs x a b 5) ∈ K.activeImage P → B) :
    SparseSix K (orderedTimes hw hs x a b) P := by
  let t := orderedTimes hw hs x a b
  let A (i : Fin 6) := K.curve (t i) ∈ K.activeImage P
  let F (j : Fin 4) := vertices K w x j ∈ K.activeImage P
  have cover (i : Fin 6) (hi : A i) :
      (∃ j, F j ∧ i = frameIndex j) ∨ (i = 2 ∧ R) ∨ (i = 5 ∧ B) := by
    fin_cases i
    · exact Or.inl ⟨0,hi,rfl⟩
    · exact Or.inl ⟨1,hi,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,red hi⟩)
    · exact Or.inl ⟨2,hi,rfl⟩
    · exact Or.inl ⟨3,hi,rfl⟩
    · exact Or.inr (Or.inr ⟨rfl,blue hi⟩)
  by_cases one : ∃ j, F j
  · obtain ⟨j,hj⟩ := one
    by_cases two : ∃ k, j ≠ k ∧ F k
    · obtain ⟨k,jk,hk⟩ := two
      obtain ⟨nr,nb⟩ := h.single j k jk hj hk
      apply fewer (A := A) (frameIndex j) (frameIndex k)
      intro i hi
      rcases cover i hi with ⟨u,hu,rfl⟩|⟨_,r⟩|⟨_,q⟩
      · by_cases ju : j = u
        · exact Or.inl (congrArg _ ju.symm)
        by_cases ku : k = u
        · exact Or.inr (congrArg _ ku.symm)
        exact (h.frames j k u jk ju ku hj hk hu).elim
      · exact (nr r).elim
      · exact (nb q).elim
    have all (u) (hu : F u) : u = j := by
      by_contra e
      exact two ⟨u,Ne.symm e,hu⟩
    by_cases hr : R
    · apply fewer (A := A) (frameIndex j) 2
      intro i hi
      rcases cover i hi with ⟨u,hu,rfl⟩|⟨e,_⟩|⟨_,q⟩
      · exact Or.inl (congrArg _ (all u hu))
      · exact Or.inr e
      · exact (h.both j hj hr q).elim
    apply fewer (A := A) (frameIndex j) 5
    intro i hi
    rcases cover i hi with ⟨u,hu,rfl⟩|⟨_,r⟩|⟨e,_⟩
    · exact Or.inl (congrArg _ (all u hu))
    · exact (hr r).elim
    · exact Or.inr e
  apply fewer (A := A) 2 5
  intro i hi
  rcases cover i hi with ⟨u,hu,_⟩|⟨e,_⟩|⟨e,_⟩
  · exact (one ⟨u,hu⟩).elim
  · exact Or.inl e
  · exact Or.inr e

private theorem sparse_frames {K : Knot} {τ w : ℝ} {x : FrameBase τ} {P : Set Space}
    {A : Set (FrameBase τ)} (h : SparseClocks K w (Support.planes K) A) (hx : x ∈ A)
    (hp : P ∈ Support.planes K) (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : vertices K w x i ∈ K.activeImage P) (hj : vertices K w x j ∈ K.activeImage P)
    (hk : vertices K w x k ∈ K.activeImage P) : False := by
  have all : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∃ d : Fin 4, ∀ u, u ≠ d → u = a ∨ u = b ∨ u = c := by decide
  obtain ⟨d,hd⟩ := all i j k ij ik jk
  apply h x hx d
  intro u hu
  refine ⟨P,Or.inl hp,?_⟩
  rcases hd u hu with rfl|rfl|rfl
  · exact hi
  · exact hj
  · exact hk


set_option maxHeartbeats 1200000 in
theorem choose_hits (K : Knot) {τ w ν : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (Hit : Bool → (FrameBase τ → ℝ → Model.Point) → Set Space → Set (FrameBase τ))
    (possible : ∀ i, MissPossible K hw hs ν (Hit i))
    (T : Set (Set (FrameBase τ))) (count : T.Countable)
    (good : ∀ A ∈ T, IsCompact A ∧ (∀ x ∈ A, ¬ CollinearFrame K hw hs x) ∧
      SparseClocks K w (Support.planes K) A) :
    ∃ E : Errors τ, (∀ i, Continuous (E i).uncurry) ∧
      (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) ∧
      (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) ∧
      ∀ x ∈ ⋃₀ T, ∀ P ∈ Support.planes K,
        SparseHits K w x P (x ∈ Hit false (E false) P) (x ∈ Hit true (E true) P) := by
  letI : Countable T := count.to_subtype
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  let J := T × Support.planes K × Fin 4
  let A (j : J) := {x ∈ j.1.val | vertices K w x j.2.2 ∈ K.activeImage j.2.1.val}
  have smallA (j : J) : IsCompact (A j) ∧ Cuttable (A j) :=
    sparse_one K hs (good _ j.1.property).1 (good _ j.1.property).2.2
      (fun _ => listed_closed) _ (Or.inl j.2.1.property)
  let I := T × Support.planes K × FramePair
  let B (i : I) := {x ∈ i.1.val |
    vertices K w x i.2.2.val.1 ∈ K.activeImage i.2.1.val ∧
    vertices K w x i.2.2.val.2 ∈ K.activeImage i.2.1.val}
  let targets (Y : Set (FrameBase τ) × Set Space) :=
    IsCompact Y.1 ∧ IsTotallyDisconnected Y.1 ∧ (∀ x ∈ Y.1, ¬ CollinearFrame K hw hs x) ∧
      Y.2 ∈ Support.planes K
  let D (i : I) := (B i,i.2.1.val)
  have dgood (i) : targets (D i) := by
    have closed (k : Fin 4) : IsClosed {x : FrameBase τ |
        vertices K w x k ∈ K.activeImage i.2.1.val} :=
      (K.activeImage_compact _).isClosed.preimage ((continuous_apply k).comp (vertices_continuous K w))
    obtain ⟨c,n,s⟩ := good _ i.1.property
    exact ⟨c.inter_right ((closed _).inter (closed _)),
      sparse_two K hs s (fun _ => listed_closed) i.2.2.property (Or.inl i.2.1.property) (Or.inl i.2.1.property),
      fun x hx => n x hx.1,i.2.1.property⟩
  choose F cuts thin using fun j => (smallA j).2
  let G (u : J × ℕ) := (A u.1 ∩ F u.1 u.2,u.1.2.1.val)
  have rg : ∀ y ∈ range D ∪ range G, targets y := by
    rintro _ (⟨i,rfl⟩|⟨⟨j,n⟩,rfl⟩)
    · exact dgood i
    obtain ⟨cf,df⟩ := cuts j n
    exact ⟨(smallA j).1.inter_right cf.isClosed,fun V sub => df V (sub.trans inter_subset_right),
      fun x hx => (good _ j.1.property).2.1 x hx.1.1,j.2.1.property⟩
  obtain ⟨r,cr,sr,br,cl,off⟩ := possible false (range D ∪ range G)
    ((countable_range D).union (countable_range G)) rg
  let H (j : J) := (A j ∩ Hit false r j.2.1.val,j.2.1.val)
  have bg : ∀ y ∈ range D ∪ range H, targets y := by
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact dgood i
    refine ⟨(smallA j).1.inter_right (cl _ j.2.1.property),thin j _ inter_subset_left ?_,
      fun x hx => (good _ j.1.property).2.1 x hx.1.1,j.2.1.property⟩
    intro n x hx hf
    exact off (G (j,n)) (Or.inr (mem_range_self _)) x ⟨hx.1,hf⟩ hx.2
  obtain ⟨b,cb,sb,bb,_,avoid⟩ := possible true (range D ∪ range H)
    ((countable_range D).union (countable_range H)) bg
  refine ⟨fun i => if i then b else r,?_,?_,?_,?_⟩
  · intro i; cases i; exact cr; exact cb
  · intro i; cases i; exact sr; exact sb
  · intro i; cases i; exact br; exact bb
  intro x hx P hp
  obtain ⟨U,hu,xu⟩ := mem_sUnion.mp hx
  refine ⟨sparse_frames (good U hu).2.2 xu hp,?_,?_⟩
  · intro j k jk hj hk
    let i : I := (⟨U,hu⟩,⟨P,hp⟩,⟨(j,k),jk⟩)
    have mem : x ∈ B i := ⟨xu,hj,hk⟩
    exact ⟨off (D i) (Or.inl (mem_range_self _)) x mem,
      avoid (D i) (Or.inl (mem_range_self _)) x mem⟩
  intro i hi hr
  let j : J := (⟨U,hu⟩,⟨P,hp⟩,i)
  exact avoid (H j) (Or.inr (mem_range_self _)) x ⟨⟨xu,hi⟩,hr⟩

end
end Tame.Ray.Box
