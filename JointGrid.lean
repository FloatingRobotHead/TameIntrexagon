module

public import ConePath

@[expose] public section

/-! Simultaneous closed targets on a fixed grid. A time change lets the
continuation argument treat even the endpoints as interior visits. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w lo hi : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {S : PairLevel → Set (TestPoint τ)} {T : ℕ → PairLevel} {C : Bool → FrameBase τ → ℝ}

def JointReach (K : Knot) {τ : ℝ} (w lo hi : ℝ) (S : PairLevel → Set (TestPoint τ))
    (T : ℕ → PairLevel) (U : ℕ → Set FourPoints) : Prop :=
  ∀ G : Time → PairLevel, Continuous G → (∀ u i, G u i ∈ Icc lo hi) →
  ∀ t : ℕ → Time, (∀ n, (t n).val ∈ Ioo (0:ℝ) 1) →
  ∀ r : ℕ → ℕ, (∀ n, G (t n) = T (r n)) →
  ∃ V : Set FourPoints, IsCompact V ∧ IsConnected V ∧
    (∀ v ∈ V, ∃ u, v ∈ TestFrames K w S (G u)) ∧ ∀ n, (V ∩ U (r n)).Nonempty

theorem joint_finite_visit {U : ℕ → Set FourPoints} (no : ¬ HasTrefoilHexagon K)
    (reach : JointReach K w lo hi S T U) (subU : ∀ n, U n ⊆ TestFrames K w S (T n))
    (eqs : TestEquations K hw hs lo hi S C) (hT : ∀ n, T n ∈ levelsIn lo hi)
    (ctrl : GridControl K hw hs T C)
    (sel : ∀ z ∈ S (T 0), Selected K hw hs z.1) (s : Finset ℕ) :
    ∃ P ∈ Support.planes K, ∃ V ⊆ Visited K w lo hi S ∩ InPlane P, IsConnected V ∧
      (V ∩ U 0).Nonempty ∧ ∀ n ∈ s, (V ∩ U n).Nonempty := by
  obtain ⟨G,cg,lg,base,visit,grid⟩ := grid_path T hT s
  let r (n : ℕ) := if n ∈ s then n else 0
  have visits (n : ℕ) : ∃ u, G u = T (r n) := by
    by_cases h : n ∈ s
    · simpa [r,h] using visit n h
    simpa [r,h] using base
  choose u hu using visits
  let φ (v : Time) : Time := projIcc 0 1 zero_le_one (2*v.val - 1/2)
  have cφ : Continuous φ :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have interior (n : ℕ) : (u n).val / 2 + 1/4 ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [(u n).property.1], by linarith [(u n).property.2]⟩
  let t (n : ℕ) : Time := ⟨_,Ioo_subset_Icc_self (interior n)⟩
  have right (n : ℕ) : φ (t n) = u n := by
    change projIcc 0 1 zero_le_one (2*((u n).val / 2 + 1/4) - 1/2) = u n
    rw [show 2*((u n).val / 2 + 1/4) - 1/2 = (u n).val by ring,
      projIcc_of_mem _ (u n).property]
  obtain ⟨V,cv,con,on,hit⟩ := reach (G ∘ φ) (cg.comp cφ) (fun v => lg (φ v)) t interior r
    (fun n => (congrArg G (right n)).trans (hu n))
  have anchorHit : (V ∩ U 0).Nonempty := by simpa [r] using hit 0
  have lifts (v) (hv : v ∈ V) : ∃ a, ∃ z ∈ S (G a), vertices K w z.1 = v := by
    obtain ⟨a,_,⟨z,hz,rfl⟩,e⟩ := on v hv
    exact ⟨φ a,z,hz,e⟩
  have sub : V ⊆ Visited K w lo hi S := by
    intro v hv
    obtain ⟨a,h⟩ := lifts v hv
    exact ⟨_,lg a,h⟩
  have anchor : ∃ v ∈ V, v ∈ Covered K := by
    obtain ⟨v,hv,h0⟩ := anchorHit
    obtain ⟨x,⟨z,hz,rfl⟩,rfl⟩ := subU 0 h0
    refine ⟨_,hv,covered_iff.mpr ?_⟩
    obtain ⟨_,fit,_⟩ := eqs _ (hT 0) z hz
    by_cases cf : CollinearFrame K hw hs z.1
    · have h := sel z hz
      exact flat_listed h.1 cf (h.2.1 (fit_completed fit (eqs _ (hT 0) z hz).2.2 cf))
    exact listed_of_fit (x := z.1) (a := z.2.1) (b := z.2.2.1) no fit cf
  obtain ⟨D,count,thin,control⟩ := ctrl
  have casesV : ∀ v ∈ V, ∃ x : FrameBase τ, vertices K w x = v ∧ GoodRear K hw hs x ∧
      (¬ CollinearFrame K hw hs x → v ∈ Covered K) ∧
      (CollinearFrame K hw hs x → Completed K hw hs x ∧ AtMostOne K v ∧
        (v ∉ Covered K → v ∈ ⋃₀ D)) := by
    intro v hv
    obtain ⟨a,z,hz,e⟩ := lifts v hv
    obtain ⟨eq,fit,ahead⟩ := eqs _ (lg a) z hz
    obtain ⟨n,i,hi⟩ := grid a
    obtain ⟨g,one⟩ := control n i z.1 ((eq i).trans hi)
    refine ⟨z.1,e,g,?_,?_⟩
    · intro off
      rw [← e]
      exact covered_iff.mpr (listed_of_fit (x := z.1) (a := z.2.1) (b := z.2.2.1) no fit off)
    intro cf
    have co := fit_completed fit ahead cf
    exact ⟨co.completed,e ▸ one co cf⟩
  have cover : V \ Covered K ⊆ ⋃₀ D := by
    rintro v ⟨hv,bad⟩
    obtain ⟨x,_,_,noncol,line⟩ := casesV v hv
    exact (line (Classical.byContradiction (fun h => bad (noncol h)))).2.2 bad
  obtain ⟨P,p,inc⟩ := across_grid_frames (τ := τ) (hw := hw) (hs := hs) cv con anchor
    (by
      intro v hv
      obtain ⟨x,e,g,a,b⟩ := casesV v hv
      exact ⟨x,e,g,a,fun cf => ⟨(b cf).1,(b cf).2.1⟩⟩) D count thin cover
  refine ⟨P,p,V,fun v hv => ⟨sub hv,inc v hv⟩,con,anchorHit,?_⟩
  intro n hn
  simpa [r,hn] using hit n

theorem joint_countable_visit {U : ℕ → Set FourPoints} (no : ¬ HasTrefoilHexagon K)
    (reach : JointReach K w lo hi S T U) (subU : ∀ n, U n ⊆ TestFrames K w S (T n))
    (eqs : TestEquations K hw hs lo hi S C) (hT : ∀ n, T n ∈ levelsIn lo hi)
    (ctrl : GridControl K hw hs T C)
    (sel : ∀ z ∈ S (T 0), Selected K hw hs z.1)
    (closed : ∀ n, IsClosed (U n)) (label : Labelled K hw hs (S (T 0))) :
    ∃ P ∈ Support.planes K, SpannedByArcs K P ∧
      ∃ B ⊆ InSection K P, IsCompact B ∧ IsConnected B ∧ ∀ n, (B ∩ U n).Nonempty := by
  obtain ⟨f,_,fin,att,sp,_⟩ := label
  let D := {P | P ∈ range f ∧ P ∈ Support.planes K ∧ SpannedByArcs K P}
  have fd : D.Finite := fin.subset fun _ h => h.1
  suffices ∃ P ∈ D, ∃ B ⊆ InSection K P, IsCompact B ∧ IsConnected B ∧
      ∀ n, (B ∩ U n).Nonempty by
    obtain ⟨P,hp,b⟩ := this
    exact ⟨P,hp.2.1,hp.2.2,b⟩
  apply Continuation.finite_components fd (InSection K) (fun _ h => section_compact h.2.1) U closed
  intro s
  obtain ⟨P,p,V,sub,conn,anchor,hit⟩ := joint_finite_visit no reach subU eqs hT ctrl sel s
  have sv : V ⊆ InSection K P := by
    intro y hy j
    obtain ⟨l,_,z,_,rfl⟩ := (sub hy).1
    exact ⟨vertices_mem K w z.1 j,(sub hy).2 j⟩
  refine ⟨P,?_,V,sv,conn,anchor,hit⟩
  obtain ⟨v,hv,h0⟩ := anchor
  obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := subU 0 h0
  have on : Carries K w z.1 P := by
    unfold Carries
    rw [e]
    exact (sub hv).2
  obtain ⟨g,one⟩ := at_grid_test ctrl eqs 0 (hT 0) hz
  let x : ↥(Prod.fst '' S (T 0)) := ⟨z.1,mem_image_of_mem _ hz⟩
  have fe : f x = P := attached_eq_of_grid g one (att x) p on
  refine ⟨⟨x,fe⟩,p,?_⟩
  obtain ⟨_,_,_,_,_,fit⟩ := (eqs _ (hT 0) z hz).2.1
  obtain ⟨onZ,sparse⟩ := sp ⟨z,hz⟩
  rw [← fe]
  exact (att x).spanned g fit onZ sparse

end
end Tame.Ray.Box
