module

public import KernelData
public import Tame.Continuum

@[expose] public section

/-!
# Compact exhaustion of collinear completions

Keep both additional times until after cutting up the open conditions.
Projection of a closed piece then retains its two witnesses even at a
limit of frames. Closing the projected locus directly could merge times.
-/
namespace Tame.Ray.Box
open Set Topology Filter
noncomputable section

theorem completed_pieces (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) :
    ∃ F : ℕ → Set (FrameBase τ), (∀ n, IsCompact (F n)) ∧
      ∀ x, Completed K hw hs x ↔ ∃ n, x ∈ F n := by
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
  let U := {p : X | StrictMono (t p) ∧ t p 5 < t p 0 + 1 ∧ SeparatedTriples K (P p)}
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
    exact om.inter ((isOpen_lt (ct 5) ((ct 0).add continuous_const)).inter
      ((isOpen_separatedTriples K).preimage (continuous_pi cp)))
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
  refine ⟨fun n => Prod.fst '' (C n ∩ D),
    fun n => ((cC n).inter cd).isCompact.image continuous_fst,?_⟩
  intro x
  constructor
  · rintro ⟨a,b,ord,width,sep,onLine⟩
    have h : (x,a,b) ∈ ⋃ n, C n := by rw [eq]; exact ⟨ord,width,sep⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact ⟨n,(x,a,b),⟨hn,onLine⟩,rfl⟩
  · rintro ⟨n,⟨y,a,b⟩,⟨hn,onLine⟩,rfl⟩
    obtain ⟨ord,width,sep⟩ := sub n hn
    exact ⟨a,b,ord,width,sep,onLine⟩

end
end Tame.Ray.Box
