module
public import Collisions
public import Laminar

/-!
# Descent through a tower

If an embedded disk at the top fails to give one at the bottom, there is
a specific first failing projection in that same tower. The failure
persists for every embedded representative upstairs with the same
projected rim and interior constraint. For each such representative the
double locus is nonempty, compact, free of triple points and bounded
away from the rim. Any realization by the indicated crossing charts and
source cuts contradicts failure by simultaneous surgery.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Radial
noncomputable section

section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X}

structure Upstairs (p : ConnectedCover X) (a : T → X) (U : Set X) where
  d : StandardDisk → p.E
  emb : IsClosedEmbedding d
  edge : ∀ s, p.q (d (diskBoundary s)) = a s
  inside : ∀ z : StandardDisk, ‖z.val‖ < 1 → p.q (d z) ∈ U

namespace Upstairs
variable (D : Upstairs p a U)
def shadow := p.q ∘ D.d

omit [T2Space X] in
theorem continuous : Continuous D.shadow := p.cov.continuous.comp D.emb.continuous

omit [T2Space X] in
theorem locally : IsLocallyInjective D.shadow :=
  local_comp D.emb.continuous (fun _ =>
    ⟨univ,isOpen_univ,mem_univ _,D.emb.injective.injOn⟩)
    p.cov.isLocalHomeomorph.isLocallyInjective

theorem resolved (two : p.Two) (data : BandProjection D.shadow U) : Spans a U :=
  data.resolve D.continuous (AtMostTwo.proj two D.emb.injective) D.edge D.inside

theorem simple (inj : Injective D.shadow) : Spans a U :=
  ⟨D.shadow,D.continuous.isClosedEmbedding inj,D.edge,D.inside⟩

theorem obstruction (two : p.Two) (ia : Injective a) (outside : ∀ t, a t ∉ U)
    (bad : ¬ Spans a U) :
    (collisions D.shadow).Nonempty ∧ IsCompact (collisions D.shadow) ∧
    AtMostTwo D.shadow ∧ IsLocallyInjective D.shadow ∧
    (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z w : StandardDisk, r < ‖z.val‖ →
      D.shadow z = D.shadow w → z = w) ∧ IsEmpty (BandProjection D.shadow U) := by
  refine ⟨?_,(collisions_closed two D.emb.isEmbedding).isCompact,
    AtMostTwo.proj two D.emb.injective,D.locally,
    protected_projection two D.emb.isEmbedding ia outside D.edge D.inside,
    ⟨fun data => bad (D.resolved two data)⟩⟩
  by_contra e
  exact bad (D.simple (fun {z w} h => by
    by_contra ne
    exact e ⟨(z,w),ne,h⟩))
end Upstairs
end

abbrev DoubleStep {D : Type} [TopologicalSpace D] := Move (D := D) Full (fun _ p => p.Two)

section
variable {D : Type} [TopologicalSpace D] {A B C S : Stage D} {j k : ℕ}

theorem join_chain (l : Chain DoubleStep A B j) (r : Chain DoubleStep B C k) :
    Chain DoubleStep A C (k+j) := by
  induction l with
  | nil => exact r
  | cons h _ ih => exact Chain.cons h (ih r)

theorem unique_projection (full : Full B) (q r : Projection A B) : q.q = r.q := by
  funext y
  obtain ⟨z,rfl⟩ := full y
  exact (q.proj z).trans (r.proj z).symm

/-- Projecting the rim to the initial space detects both equality and
the old boundary. -/
theorem rim_at_level (q : Projection S A) (l : T → D) (O : Set S.X)
    (ia : Injective (S.f ∘ l)) (oa : ∀ s, S.f (l s) ∉ O) :
    Injective (A.f ∘ l) ∧ ∀ s, (A.f ∘ l) s ∉ regularPart q.q O :=
  ⟨fun {s t} e => ia ((q.proj _).symm.trans ((congrArg q.q e).trans (q.proj _))),
   fun s h => oa s (by rw [← q.proj]; exact h.1)⟩

/-- The selected step is in the given chain, with a prepath and suffix.
The embedded disk enters the full cover via the inclusion of the next
level. The output can be used for failure analysis independently of
any chosen general position theorem. -/
structure Failure (S B : Stage D) (j : ℕ) (l : T → D) (O : Set S.X) where
  i : ℕ
  k : ℕ
  count : i + k + 1 = j
  A : Stage D
  C : Stage D
  start : Chain DoubleStep (imageStage S) A i
  finish : Chain DoubleStep C B k
  r : Projection S A
  p : ConnectedCover A.X
  two : p.Two
  u : C.X → p.E
  cu : Continuous u
  iu : Injective u
  projects : ∀ x, p.q (u (C.f x)) = A.f x
  up : Upstairs p (A.f ∘ l) (regularPart r.q O)
  retained : range up.d ⊆ range u
  bad : ¬ Spans (A.f ∘ l) (regularPart r.q O)

theorem first_failure [CompactSpace D] (prepath : Chain DoubleStep (imageStage S) A k)
    (path : Chain DoubleStep A B j) (l : T → D) (O : Set S.X)
    (r : Projection S A) (t : Projection S B)
    (bad : ¬ Spans (A.f ∘ l) (regularPart r.q O))
    (good : Spans (B.f ∘ l) (regularPart t.q O)) :
    Nonempty (Failure S B (k+j) l O) := by
  induction path generalizing k with
  | nil A =>
    have eq := unique_projection (prepath.good (imageStage_full _)) r t
    rw [eq] at bad
    exact (bad good).elim
  | @cons A C B j step tail ih =>
    have pre : Chain DoubleStep (imageStage S) C (k+1) := by
      have h := join_chain prepath (Chain.cons step (Chain.nil C))
      simpa only [Nat.add_comm 1] using h
    obtain ⟨fa,fc,p,two,u,cu,iu,eq⟩ := step
    let v := p.q ∘ u
    have cv : Continuous v := p.cov.continuous.comp cu
    let s : Projection S C := ⟨r.q ∘ v,r.cont.comp cv,
      fun x => (congrArg r.q (eq x)).trans (r.proj x)⟩
    by_cases g : Spans (C.f ∘ l) (regularPart s.q O)
    · obtain ⟨d,ed,bd,od⟩ := g
      have eu : IsClosedEmbedding u := by
        letI : CompactSpace C.X := fc.compact
        exact cu.isClosedEmbedding iu
      have reg := regularPart_down r.cont (local_image prepath fa r) cv O
      let up : Upstairs p (A.f ∘ l) (regularPart r.q O) := {
        d := u ∘ d
        emb := eu.comp ed
        edge := fun z => (congrArg v (bd z)).trans (eq _)
        inside := fun z hz => reg (od z hz) }
      exact ⟨⟨k,j,by omega,A,C,prepath,tail,r,p,two,u,cu,iu,eq,up,
        by rintro _ ⟨x,rfl⟩; exact ⟨d x,rfl⟩,bad⟩⟩
    rw [show k+(j+1) = (k+1)+j by omega]
    exact ih pre s t g good

theorem descend_or_fail [CompactSpace D] (path : Chain DoubleStep (imageStage S) B j)
    (l : T → D) (O : Set S.X) (t : Projection S B)
    (good : Spans (B.f ∘ l) (regularPart t.q O)) :
    Spans (S.f ∘ l) O ∨ Nonempty (Failure S B j l O) := by
  by_cases h : Spans (S.f ∘ l) O
  · exact Or.inl h
  right
  let r : Projection S (imageStage S) := ⟨Subtype.val,continuous_subtype_val,fun _ => rfl⟩
  have bad : ¬ Spans ((imageStage S).f ∘ l) (regularPart r.q O) := by
    rintro ⟨d,ed,bd,od⟩
    apply h
    exact ⟨r.q ∘ d,(r.cont.comp ed.continuous).isClosedEmbedding
      (Subtype.val_injective.comp ed.injective),
      fun s => congrArg r.q (bd s),fun z hz => (od z hz).1⟩
  simpa only [Nat.zero_add] using first_failure (Chain.nil _) path l O r t bad good

end
end
end WeakSakuma
end
