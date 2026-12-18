module

public import GridVisit
public import FiniteComponents
public import ClosedHits

@[expose] public section

/-!
A single anchor fixes finitely many possible planes. A finite set of
positive tests can be handled in one sufficiently wide box. Exact transfer
back to each test's own box makes its target closed, independently of
which finite set was used. The compactness argument then fixes all four
section components at once.
-/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ H : ℝ} {lo W : ℕ → ℝ} {T : ℕ → PairLevel} {a : ℕ → ℕ}
  {C : ℕ → Bool → FrameBase τ → ℝ} {S : ℕ → PairLevel → Set (TestPoint τ)}

def InSection (K : Knot) (P : Set Space) : Set FourPoints :=
  {v | ∀ j, v j ∈ range K.curve ∩ P}

theorem section_compact {P : Set Space} (hp : P ∈ Support.planes K) :
    IsCompact (InSection K P) := by
  exact isCompact_pi_infinite (fun _ => (knot_compact K).inter_right (listed_closed hp))

def Transferable (K : Knot) (lo W : ℕ → ℝ) (H : ℝ)
    (S : ℕ → PairLevel → Set (TestPoint τ)) : Prop :=
  ∀ a b l, l ∈ levelsIn (lo b) H → ∀ z ∈ S a l,
    ∃ z' ∈ S b l, vertices K (W b) z'.1 = vertices K (W a) z.1

theorem Transferable.frames (tr : Transferable K lo W H S) (k b : ℕ)
    {l : PairLevel} (hl : l ∈ levelsIn (lo b) H) :
    TestFrames K (W k) (S k) l ⊆ TestFrames K (W b) (S b) l := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨y,hy,e⟩ := tr k b l hl z hz
  exact ⟨y.1,mem_image_of_mem _ hy,e⟩

theorem GridControl.reindex {w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {c : Bool → FrameBase τ → ℝ} (h : GridControl K hw hs T c) (r : ℕ → ℕ) :
    GridControl K hw hs (T ∘ r) c := by
  obtain ⟨D,count,thin,test⟩ := h
  exact ⟨D,count,thin,fun n => test (r n)⟩

theorem global_visit (hw : ∀ k, 0 < W k) (hs : ∀ k, W k < 1/2)
    (no : ¬ HasTrefoilHexagon K) (anti : Antitone lo)
    (corner : ∀ k, T 0 ∈ levelsIn (lo k) H)
    (inside : ∀ n, T n ∈ levelsIn (lo (a n)) H)
    (ctrl : ∀ k, GridControl K (hw k) (hs k) T (C k))
    (sel : ∀ k n x, (∀ i, growth K (hw k) (hs k) x i * C k i x = T n i) →
      Selected K (hw k) (hs k) x)
    (eqs : ∀ k, TestEquations K (hw k) (hs k) (lo k) H (S k) (C k))
    (compact : ∀ k l, l ∈ levelsIn (lo k) H → IsCompact (S k l))
    (reach : ∀ k, Reaches K (W k) (lo k) H (S k))
    (tr : Transferable K lo W H S)
    (label : Labelled K (hw 0) (hs 0) (S 0 (T 0))) :
    ∃ P ∈ Support.planes K, SpannedByArcs K P ∧
      ∃ B ⊆ InSection K P, IsCompact B ∧ IsConnected B ∧
        ∀ n, (B ∩ TestFrames K (W (a n)) (S (a n)) (T n)).Nonempty := by
  classical
  obtain ⟨f,_,fin,att,sp,_⟩ := label
  let D := {P | P ∈ range f ∧ P ∈ Support.planes K ∧ SpannedByArcs K P}
  have fd : D.Finite := fin.subset fun _ h => h.1
  let F := fun n => TestFrames K (W (a n)) (S (a n)) (T n)
  have closed (n) : IsClosed (F n) :=
    (((compact (a n) _ (inside n)).image continuous_fst).image
      (vertices_continuous K (W (a n)))).isClosed
  suffices ∃ P ∈ D, ∃ B ⊆ InSection K P, IsCompact B ∧ IsConnected B ∧
      ∀ n, (B ∩ F n).Nonempty by
    obtain ⟨P,hp,b⟩ := this
    exact ⟨P,hp.2.1,hp.2.2,b⟩
  apply Continuation.finite_components fd (InSection K) (fun _ h => section_compact h.2.1) F closed
  intro s
  let k := s.sup a
  let r (n : ℕ) := if n ∈ s then n else 0
  have zero : (T ∘ r) 0 = T 0 := by simp [r]
  have levels (n : ℕ) : (T ∘ r) n ∈ levelsIn (lo k) H := by
    by_cases hn : n ∈ s
    · have le : a n ≤ k := Finset.le_sup (f := a) hn
      simp only [Function.comp_apply,r,if_pos hn]
      exact fun i => ⟨(anti le).trans (inside n i).1,(inside n i).2⟩
    simpa [r,hn] using corner k
  have base : ∀ z ∈ S k ((T ∘ r) 0), Selected K (hw k) (hs k) z.1 := by
    rw [zero]
    exact fun z hz => sel k 0 z.1 (eqs k _ (corner k) z hz).1
  obtain ⟨P,p,V,sub,conn,anchor,hit⟩ := finite_visit no (reach k) (eqs k)
    levels ((ctrl k).reindex r) base s
  rw [zero] at anchor
  obtain ⟨v,hv,h0⟩ := anchor
  have sv : V ⊆ InSection K P := by
    intro y hy j
    obtain ⟨l,_,z,_,rfl⟩ := (sub hy).1
    exact ⟨vertices_mem K (W k) z.1 j,(sub hy).2 j⟩
  have anchorPlane : P ∈ D := by
    obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := tr.frames k 0 (corner 0) h0
    have on : Carries K (W 0) z.1 P := by
      unfold Carries
      rw [e]
      exact (sub hv).2
    obtain ⟨g,one⟩ := at_grid_test (ctrl 0) (eqs 0) 0 (corner 0) hz
    let x : ↥(Prod.fst '' S 0 (T 0)) := ⟨z.1,mem_image_of_mem _ hz⟩
    have fe : f x = P := attached_eq_of_grid g one (att x) p on
    refine ⟨⟨x,fe⟩,p,?_⟩
    obtain ⟨_,_,_,_,_,fit⟩ := (eqs 0 _ (corner 0) z hz).2.1
    obtain ⟨onZ,sparse⟩ := sp ⟨z,hz⟩
    rw [← fe]
    exact (att x).spanned g fit onZ sparse
  refine ⟨P,anchorPlane,V,sv,conn,⟨v,hv,tr.frames k (a 0) (inside 0) h0⟩,?_⟩
  intro n hn
  obtain ⟨y,hy,h⟩ := hit n hn
  have e : (T ∘ r) n = T n := by simp [r,hn]
  rw [e] at h
  exact ⟨y,hy,tr.frames k (a n) (inside n) h⟩

theorem fill_levels {B : Set FourPoints} (_hc : IsCompact B)
    (dense : ∀ k, levelsIn (lo k) H ⊆ closure (T '' {n | a n = k}))
    (closed : ∀ k, IsClosed {l | ∃ z ∈ S k l, vertices K (W k) z.1 ∈ B})
    (hit : ∀ n, (B ∩ TestFrames K (W (a n)) (S (a n)) (T n)).Nonempty) :
    ∀ k l, l ∈ levelsIn (lo k) H → ∃ z ∈ S k l, vertices K (W k) z.1 ∈ B := by
  intro k l hl
  apply closure_minimal _ (closed k) (dense k hl)
  rintro _ ⟨n,hn,rfl⟩
  change a n = k at hn
  obtain ⟨v,hv,_,⟨z,hz,rfl⟩,rfl⟩ := hit n
  subst k
  exact ⟨z,hz,hv⟩

end
end Tame.Ray.Box
