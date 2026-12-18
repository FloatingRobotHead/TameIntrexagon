module
public import FlatDisk
public import SakumaV
public import FlatTriangles
public import FlatSpan

/-!
# Descent of disks carried by finitely many planes

Use the same Euclidean projection at every step. The disk retained in the
next stage embeds in the full cover, without changing its composite map
to three-space. Thus the plane bound passes unchanged to the input of
surgery. The finite line cover of the prescribed rim is inherited from
the single slope at the base of the tower.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Radial
noncomputable section

theorem Polygonal.lines {S : Set R3} (h : Polygonal S) : FlatCover S 1 := by
  obtain ⟨J,inst,a,b,eq⟩ := h
  apply FiniteHulls.lines
  refine finite_hulls (s := fun j => {a j,b j}) (toFinite univ) ?_ ?_
  · intro j _
    refine ⟨by simp,?_⟩
    by_cases e : a j = b j
    · simp [e]
    exact (ncard_pair e).le
  simpa only [convexHull_pair,mem_univ,iUnion_true] using eq

private theorem flat_chain {D : Type} [TopologicalSpace D] [CompactSpace D]
    {A B S : Stage D} {j k : ℕ}
    (prepath : Chain DoubleStep (imageStage S) A k)
    (path : Chain DoubleStep A B j)
    (l : T → D) (O : Set S.X) (e : S.X → R3) (emb : IsEmbedding e)
    (op : IsOpen O) (home : IsLocalHomeomorphOn e O)
    (ia : Injective (S.f ∘ l)) (oa : ∀ s, S.f (l s) ∉ O)
    (lines : FlatCover (range (e ∘ S.f ∘ l)) 1)
    (step : ∀ {X : Type} [TopologicalSpace X] [T2Space X] {p : Tower.ConnectedCover X}
      {a : T → X} {U : Set X} {q : X → R3} (D : Upstairs p a U), p.Two →
      Continuous q → IsLocallyInjective q → IsLocalHomeomorphOn q U →
      IsOpen U → Injective a → (∀ s, a s ∉ U) →
      FlatCover (range (q ∘ a)) 1 → FlatCover (range (q ∘ D.shadow)) 2 → FlatSpan q a U)
    (r : Projection S A) (t : Projection S B)
    (top : FlatSpan (e ∘ t.q) (B.f ∘ l) (regularPart t.q O)) :
    FlatSpan (e ∘ r.q) (A.f ∘ l) (regularPart r.q O) := by
  induction path generalizing k with
  | nil A =>
    rw [unique_projection (prepath.good (imageStage_full _)) r t]
    exact top
  | @cons A C B j move tail ih =>
    have pre : Chain DoubleStep (imageStage S) C (k+1) := by
      have h := join_chain prepath (Chain.cons move (Chain.nil C))
      simpa only [Nat.add_comm 1] using h
    obtain ⟨fa,fc,p,two,u,cu,iu,eq⟩ := move
    let v := p.q ∘ u
    have cv : Continuous v := p.cov.continuous.comp cu
    let s : Projection S C := ⟨r.q ∘ v,r.cont.comp cv,
      fun x => (congrArg r.q (eq x)).trans (r.proj x)⟩
    obtain ⟨d,ed,bd,od,fd⟩ := ih pre s t top
    have eu : IsClosedEmbedding u := by
      letI : CompactSpace C.X := fc.compact
      exact cu.isClosedEmbedding iu
    have li := local_image prepath fa r
    have reg := regularPart_down r.cont li cv O
    let up : Upstairs p (A.f ∘ l) (regularPart r.q O) := {
      d := u ∘ d
      emb := eu.comp ed
      edge := fun z => (congrArg v (bd z)).trans (eq _)
      inside := fun z hz => reg (od z hz) }
    obtain ⟨ia',oa'⟩ := rim_at_level r l O ia oa
    have rim : (e ∘ r.q) ∘ (A.f ∘ l) = e ∘ S.f ∘ l := by
      funext z
      exact congrArg e (r.proj (l z))
    have loc : IsLocalHomeomorphOn (e ∘ r.q) (regularPart r.q O) :=
      home.comp (fun _ h => h.2) (fun _ h => h.1)
    exact step (q := e ∘ r.q) up two (emb.continuous.comp r.cont)
      (li.comp_left emb.injective) loc (regularPart_open r.cont op) ia' oa'
      (by rw [rim]; exact lines) fd

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}

theorem flat_tower (H : P.Rise f) (cf : Continuous F) (pl : ChartFormulas F)
    (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (step : ∀ {X : Type} [TopologicalSpace X] [T2Space X] {p : Tower.ConnectedCover X}
      {a : T → X} {U : Set X} {q : X → R3} (D : Upstairs p a U), p.Two →
      Continuous q → IsLocallyInjective q → IsLocalHomeomorphOn q U →
      IsOpen U → Injective a → (∀ s, a s ∉ U) →
      FlatCover (range (q ∘ a)) 1 → FlatCover (range (q ∘ D.shadow)) 2 → FlatSpan q a U)
    (top : FlatSpan (P.e ∘ H.r.q) H.curve H.interiorSet) :
    FlatSpan id (slope F m) (F '' Tube)ᶜ := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  have base (s) : P.e (H.L.stage.f (H.rimSource s)) = slope F m s :=
    (H.down _).trans (h.boundary s)
  have inj : Injective (H.L.stage.f ∘ H.rimSource) := fun {s t} e =>
    em.injective ((base s).symm.trans ((congrArg P.e e).trans (base t)))
  have out (s) : H.L.stage.f (H.rimSource s) ∉ P.openPart := by
    intro e
    exact e.2 ((base s).symm ▸ slope_in F m s)
  have lines : FlatCover (range (P.e ∘ H.L.stage.f ∘ H.rimSource)) 1 := by
    rw [show P.e ∘ H.L.stage.f ∘ H.rimSource = slope F m from funext base]
    exact (slope_polygonal cf pl m).lines
  let r : Projection H.L.stage (imageStage H.L.stage) :=
    ⟨Subtype.val,continuous_subtype_val,fun _ => rfl⟩
  obtain ⟨d,ed,bd,od,fd⟩ := flat_chain (Chain.nil _) H.last.chain H.rimSource P.openPart
    P.e P.emb (P.op cf) (P.euclidean cf) inj out lines step r H.r top
  have eg : IsEmbedding (P.e ∘ r.q) := P.emb.comp IsEmbedding.subtypeVal
  refine ⟨P.e ∘ r.q ∘ d,(eg.comp ed.isEmbedding).continuous.isClosedEmbedding
    (eg.injective.comp ed.injective),?_,fun z hz => (od z hz).1.2,fd⟩
  intro s
  exact (congrArg (P.e ∘ r.q) (bd s)).trans (base s)

end Presentation.Rise
end
end WeakSakuma
end
