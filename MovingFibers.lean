module

public import KernelData
public import GridKernel
public import LinePieces
public import ExactPieces
public import PlanePieces

@[expose] public section

namespace Tame.Ray.Box
open Set Topology Split
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

theorem Completed.distinct (h : Completed K hw hs x) :
    Function.Injective (vertices K w x) := by
  obtain ⟨a,b,ord,width,_,_⟩ := h
  let t := orderedTimes hw hs x a b
  have ne (i j : Fin 6) (ij : i < j) : K.curve (t i) ≠ K.curve (t j) :=
    knot_distinct K (ord ij) (by
      exact lt_of_le_of_lt (ord.monotone (show j ≤ 5 from Fin.le_last _))
        (width.trans_le (add_le_add_left (ord.monotone (Fin.zero_le i)) _)))
  have inj : Function.Injective frameIndex := by decide
  intro i j eq
  rw [← six_frame K hw hs x a b i,← six_frame K hw hs x a b j] at eq
  apply inj
  rcases lt_trichotomy (frameIndex i) (frameIndex j) with l|e|l
  · exact (ne _ _ l eq).elim
  · exact e
  exact (ne _ _ l eq.symm).elim

theorem isOpen_flat (K : Knot) (τ w : ℝ) : IsOpen {x : FrameBase τ | FlatFrame K w x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨H,d,hn,h⟩
  have m : ∀ᶠ y in 𝓝 x, ∀ j,
      clock w y j ∈ interior (K.curve ⁻¹' {z | H z = d}) :=
    Filter.eventually_all.mpr fun j => (clock_continuous w j).continuousAt
      (isOpen_interior.mem_nhds (h j))
  exact m.mono fun _ e => ⟨H,d,hn,e⟩

/-- Two distinct clock readings determine the geometric line. Each remaining
clock belongs to the frontier of that line's contact set. -/
theorem light_fiber {A : Set (FrameBase τ)}
    (comp : ∀ x ∈ A, Completed K hw hs x)
    (act : ∀ x ∈ A, ∀ j, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x)))
    (i : FramePair) (u v : ℝ) :
    IsTotallyDisconnected {x ∈ A | clock w x i.val.1 = u ∧ clock w x i.val.2 = v} := by
  let L := axisLine (K.curve u) (K.curve v - K.curve u)
  intro T sub conn x hx y hy
  have mem (z) (hz : z ∈ T) (j) : clock w z j ∈ K.activeTimes L := by
    obtain ⟨az,hu,hv⟩ := sub hz
    have on (k) := K.activeImage_subset (axisLine_closed _ _) (act z az k)
    have eq : L = through K (wz K hw hs z) := by
      unfold L
      rw [← hu,← hv,clock_vertices,clock_vertices]
      exact chord_line (on _) (on _) ((comp z az).distinct.ne i.property)
    rw [← K.curve_mem_activeImage_iff,clock_vertices,eq]
    exact act z az j
  apply clock_injective hs
  funext j
  let f := fun z : FrameBase τ => clock w z j
  exact K.activeTimes_totallyDisconnected (axisLine_closed _ _) (f '' T)
    (image_subset_iff.mpr (fun z hz => mem z hz j))
    (conn.image f (clock_continuous w j).continuousOn) (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy)

def RegularObstruction (K : Knot) : Prop :=
  ∃ (τ w : ℝ) (hw : 0 < w) (hs : w < 1/2) (S : Set (FrameBase τ)), RegularFamily K hw hs S

theorem kernel_cover {S : Set (FrameBase τ)} (hc : IsCompact S)
    (comp : ∀ x ∈ S, Completed K hw hs x)
    (act : ∀ x ∈ S, ∀ j, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x)))
    (flat : ∀ x ∈ S, ¬ FlatFrame K w x)
    (no : ¬ RegularObstruction K) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ A ∈ C, IsCompact A ∧ Cuttable A) ∧ S ⊆ ⋃₀ C := by
  rcases projection_kernel S (pairClock w) hc (pairClock_continuous w) with
    ⟨C,cc,hc',cover⟩|⟨B,sub,hb,ne,openPairs⟩
  · refine ⟨C,cc,?_,cover⟩
    intro A ha
    obtain ⟨sub,ca,i,e⟩ := hc' A ha
    exact ⟨ca,slicing A _ _ ca (clock_continuous w i.val.1) (clock_continuous w i.val.2)
      e (light_fiber (fun x h => comp x (sub h)) (fun x h => act x (sub h)) i)⟩
  exact (no ⟨τ,w,hw,hs,B,hb,ne,openPairs,fun x h => comp x (sub h),
    fun x h => act x (sub h),fun x h => flat x (sub h)⟩).elim
