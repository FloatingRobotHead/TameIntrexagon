module

public import MovingFibers
public import FullTuples
public import RearDefs
public import GridAvoid

@[expose] public section

/-! The kernel and grid argument on the actual six lifted times.
We keep the two hits when finding the compact family and project to the
four base coordinates only when choosing the two multipliers. -/
namespace Tame.Ray.Box
open Set Topology Split
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}

theorem rear_grid {A : Set (FrameBase τ)}
    (comp : ∀ x ∈ A, Completed K hw hs x)
    (act : ∀ x ∈ A, ∀ j, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x)))
    (hc : IsCompact A) (i : FramePair) (e : interior (pairClock w i '' A) = ∅) :
    RearCuttable K hw hs A := by
  letI : Countable (rationalLines K) := (countable_range _).to_subtype
  let D (l : rationalLines K) := K.activeTimes l.val
  have cl (l : rationalLines K) : IsClosed l.val := by
    obtain ⟨L,q,rfl⟩ := l
    exact axisLine_closed _ _
  obtain ⟨F,hF,thin⟩ := slicing_avoiding A _ _ hc (clock_continuous w i.val.1)
    (clock_continuous w i.val.2) e (light_fiber comp act i) D
    (fun _ => isClosed_frontier) (fun l => K.activeTimes_interior (cl l))
  refine ⟨F,fun n => ⟨(hF n).1,(hF n).2.1,?_⟩,thin⟩
  intro x hx _ bad
  let l : rationalLines K := ⟨_,bad⟩
  have mem (j) : clock w x j ∈ D l := by
    change clock w x j ∈ K.activeTimes (through K (wz K hw hs x))
    rw [← K.curve_mem_activeImage_iff,clock_vertices]
    exact act x ((hF n).2.2.1 hx) j
  rcases (hF n).2.2.2 x hx with h|h
  · exact h l (mem _)
  exact h l (mem _)

theorem full_cover {S : Set (FullBase τ)} (hc : IsCompact S)
    (comp : ∀ z ∈ S, ForwardTuple K hw hs z)
    (act : ∀ z ∈ S, ∀ j, vertices K w z.1 j ∈ K.activeImage (through K (wz K hw hs z.1)))
    (flat : ∀ z ∈ S, ¬ FlatFrame K w z.1)
    (no : ¬ OpenPairs K) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ A ∈ C, IsCompact A ∧ RearCuttable K hw hs A) ∧ Prod.fst '' S ⊆ ⋃₀ C := by
  rcases projection_kernel S (fun i => pairClock w i ∘ Prod.fst) hc
      (fun i => (pairClock_continuous w i).comp continuous_fst) with
    ⟨C,cc,hc',cover⟩|⟨B,sub,hb,ne,openPairs⟩
  · refine ⟨(fun A => Prod.fst '' A) '' C,cc.image _,?_,?_⟩
    · rintro _ ⟨A,ha,rfl⟩
      obtain ⟨sub,ca,i,e⟩ := hc' A ha
      have ci := ca.image continuous_fst
      refine ⟨ci,rear_grid ?_ ?_ ci i ?_⟩
      · rintro x ⟨z,hz,rfl⟩
        exact (comp z (sub hz)).forget.completed
      · rintro x ⟨z,hz,rfl⟩
        exact act z (sub hz)
      · rw [← image_comp]
        exact e
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨A,ha,az⟩ := mem_sUnion.mp (cover hz)
      exact mem_sUnion.mpr ⟨_,mem_image_of_mem _ ha,mem_image_of_mem Prod.fst az⟩
  exact (no ⟨τ,w,hw,hs,B,hb,ne,openPairs,fun x h => comp x (sub h),
    fun x h => act x (sub h),fun x h => flat x (sub h)⟩).elim

theorem all_collinear_pieces (K : Knot) (hw : 0 < w) (hs : w < 1/2)
    (no : ¬ OpenPairs K) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ A ∈ C, IsCompact A ∧ RearCuttable K hw hs A) ∧
      ∀ x : FrameBase τ, CompletedForward K hw hs x →
        (∀ j, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x))) →
        ¬ FlatFrame K w x → x ∈ ⋃₀ C := by
  obtain ⟨F,cF,memF⟩ := tuple_pieces (τ := τ) K hw hs
  choose G cG memG using fun j => active_line_pieces (τ := τ) K hw hs j
  let I := ℕ × (Fin 4 → ℕ)
  let S (i : I) := F i.1 ∩ {z : FullBase τ | ∀ j, z.1 ∈ G j (i.2 j)} ∩
    {z | ¬ FlatFrame K w z.1}
  have cs (i) : IsCompact (S i) := by
    have cg : IsClosed {z : FullBase τ | ∀ j, z.1 ∈ G j (i.2 j)} := by
      rw [setOf_forall]
      exact isClosed_iInter fun j => (cG _ _).preimage continuous_fst
    exact ((cF i.1).inter_right cg).inter_right
      ((isOpen_flat K τ w).isClosed_compl.preimage continuous_fst)
  choose C cc good cover using fun i => full_cover (K := K) (hw := hw) (hs := hs) (cs i)
    (fun z h => (memF z).mpr ⟨i.1,h.1.1⟩)
    (fun z h j => (memG j z.1).mpr ⟨_,h.1.2 j⟩) (fun _ h => h.2) no
  refine ⟨⋃ i, C i,countable_iUnion cc,?_,?_⟩
  · intro A hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    exact good i A hi
  rintro x ⟨a,b,ord,width,sep,on,ah⟩ act flat
  obtain ⟨n,hn⟩ := (memF (x,a,b)).mp ⟨ord,width,sep,on,ah⟩
  choose g hg using fun j => (memG j x).mp (act j)
  obtain ⟨A,ha,xa⟩ := mem_sUnion.mp (cover (n,g) ⟨(x,a,b),⟨⟨hn,hg⟩,flat⟩,rfl⟩)
  exact mem_sUnion.mpr ⟨A,mem_iUnion.mpr ⟨_,ha⟩,xa⟩

end
end Tame.Ray.Box
