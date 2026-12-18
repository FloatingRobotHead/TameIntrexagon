module

public import Alternating
public import KernelData
public import Tame.Continuum

@[expose] public section

/-!
# Compact exhaustion with strictly forward hits

Keep both additional times until after cutting up the open conditions.
Projection of a closed piece then retains its two witnesses even at a
limit of frames. Closing the projected locus directly could merge times.
-/
namespace Tame.Ray.Box
open Set Topology Filter
open scoped RealInnerProductSpace
noncomputable section

def CompletedForward (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (x : FrameBase τ) : Prop :=
  ∃ a b : Time, let t := Split.orderedTimes hw hs x a b
                StrictMono t ∧ t 5 < t 0 + 1 ∧ SeparatedTriples K (K.curve ∘ t) ∧
                (∀ i, K.curve (t i) ∈ through K (wz K hw hs x)) ∧ Split.AheadHits K x a b

theorem CompletedForward.completed {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {x : FrameBase τ} (h : CompletedForward K hw hs x) : Completed K hw hs x := by
  obtain ⟨a,b,ord,width,sep,onLine,_⟩ := h
  exact ⟨a,b,ord,width,sep,onLine⟩


abbrev FullBase (τ : ℝ) := FrameBase τ × Time × Time

def ForwardTuple (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (z : FullBase τ) : Prop :=
  let t := Split.orderedTimes hw hs z.1 z.2.1 z.2.2
  StrictMono t ∧ t 5 < t 0 + 1 ∧ SeparatedTriples K (K.curve ∘ t) ∧
    (∀ i, K.curve (t i) ∈ through K (wz K hw hs z.1)) ∧ Split.AheadHits K z.1 z.2.1 z.2.2

theorem ForwardTuple.forget {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {z : FullBase τ} (h : ForwardTuple K hw hs z) : CompletedForward K hw hs z.1 :=
  ⟨z.2.1,z.2.2,h⟩

theorem tuple_pieces (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) :
    ∃ F : ℕ → Set (FullBase τ), (∀ n, IsCompact (F n)) ∧
      ∀ z, ForwardTuple K hw hs z ↔ ∃ n, z ∈ F n := by
  let X := FrameBase τ × Time × Time
  let t (p : X) := Split.orderedTimes hw hs p.1 p.2.1 p.2.2
  have ct (i : Fin 6) : Continuous (fun p => t p i) := by
    have a : Continuous (fun p : X => start p.1 false) :=
      (start_continuous false).comp continuous_fst
    have b : Continuous (fun p : X => start p.1 true) :=
      (start_continuous true).comp continuous_fst
    fin_cases i
    · exact a
    · exact a.add ((gap_continuous w false).comp continuous_fst)
    · exact a.add continuous_snd.fst.subtype_val
    · exact b
    · exact b.add ((gap_continuous w true).comp continuous_fst)
    · exact a.add continuous_snd.snd.subtype_val
  let P (p : X) := K.curve ∘ t p
  have cp (i : Fin 6) : Continuous (fun p => P p i) := K.continuous.comp (ct i)
  let U := {p : X | StrictMono (t p) ∧ t p 5 < t p 0 + 1 ∧ SeparatedTriples K (P p) ∧
    Split.AheadHits K p.1 p.2.1 p.2.2}
  have ou : IsOpen U := by
    have om : IsOpen {p : X | StrictMono (t p)} := by
      apply isOpen_iff_mem_nhds.mpr
      intro p hp
      change ∀ᶠ q in 𝓝 p, ∀ i j : Fin 6, i < j → t q i < t q j
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases ij : i < j
      · exact ((isOpen_lt (ct i) (ct j)).eventually_mem (x := p) (hp ij)).mono
          fun _ h _ => h
      exact Eventually.of_forall fun _ h => (ij h).elim
    have oa : IsOpen {p : X | Split.AheadHits K p.1 p.2.1 p.2.2} := by
      have dir := (cp 3).sub (cp 0)
      have e (i : Fin 6) : Continuous (fun p => ⟪P p i - P p 3,P p 3 - P p 0⟫) :=
        ((cp i).sub (cp 3)).inner dir
      have c : Continuous (fun _ : X => (0:ℝ)) := continuous_const
      exact (isOpen_lt c (e 2)).inter (isOpen_lt c (e 5))
    exact om.inter ((isOpen_lt (ct 5) ((ct 0).add continuous_const)).inter
      (((isOpen_separatedTriples K).preimage (continuous_pi cp)).inter oa))
  let D := {p : X | ∀ i, P p i ∈ through K (wz K hw hs p.1)}
  have cd : IsClosed D := by
    unfold D
    rw [setOf_forall]
    apply isClosed_iInter
    intro i
    simp_rw [wz_line, (axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)]
    exact isClosed_eq (lineCode_eval_continuous
      ((K.continuous.comp (start_continuous true)).comp continuous_fst)
      ((chord_continuous K w).comp continuous_fst)
      (fun p => chord_ne K hw hs p.1) (cp i)) continuous_const
  obtain ⟨C,cC,sub,eq,_⟩ := ou.exists_iUnion_isClosed
  refine ⟨fun n => C n ∩ D,fun n => ((cC n).inter cd).isCompact,?_⟩
  intro x
  constructor
  · rintro ⟨ord,width,sep,onLine,forward⟩
    have h : x ∈ ⋃ n, C n := by rw [eq]; exact ⟨ord,width,sep,forward⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact ⟨n,hn,onLine⟩
  · rintro ⟨n,hn,onLine⟩
    obtain ⟨ord,width,sep,forward⟩ := sub n hn
    exact ⟨ord,width,sep,onLine,forward⟩

def RegularTuple {τ : ℝ} (w : ℝ) (S : Set (FullBase τ)) (x : FullBase τ) : Prop :=
  ∀ i : FramePair, ∀ U ∈ 𝓝 x, pairClock w i x.1 ∈ interior ((pairClock w i ∘ Prod.fst) '' (U ∩ S))

structure FullFamily (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (S : Set (FullBase τ)) : Prop where
  compact : IsCompact S
  nonempty : S.Nonempty
  regular : Dense {z : S | RegularTuple w S z.val}
  complete : ∀ z ∈ S, ForwardTuple K hw hs z
  active : ∀ z ∈ S, ∀ j, vertices K w z.1 j ∈ K.activeImage (through K (wz K hw hs z.1))
  nonflat : ∀ z ∈ S, ¬ FlatFrame K w z.1

def OpenPairs (K : Knot) : Prop :=
  ∃ (τ w : ℝ) (hw : 0 < w) (hs : w < 1/2) (S : Set (FullBase τ)), FullFamily K hw hs S

end
end Tame.Ray.Box
