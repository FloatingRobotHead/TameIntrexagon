module

public import JointData

@[expose] public section

/-!
# A single grid for all connected sets through covered frames

The path visits each requested test at an interior time. Every continuum
in the sweep with one covered physical frame lies in a single listed
section. The witness and the plane may depend on the continuum.
-/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot}

theorem Marked.covered {R : ConeTest K} (h : Marked R) (no : ¬ HasTrefoilHexagon K) :
    R.B ⊆ Covered K := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  apply covered_iff.mpr
  by_cases cf : CollinearFrame K R.hw R.hs z.1
  · obtain ⟨f,_,_,att,_⟩ := h.reg.lab
    let x : ↥(Prod.fst '' R.S) := ⟨z.1,mem_image_of_mem _ hz⟩
    exact ⟨f x,(att x).listed_of_collinear (h.reg.good z hz) cf,(att x).onFrame⟩
  exact listed_of_fit (x := z.1) (a := z.2.1) (b := z.2.2.1) no
    ⟨_,_,_,_,_,(h.reg.real z hz).fit⟩ cf

theorem ConeTest.Chart.base_subset {D R : ConeTest K} (chart : ConeTest.Chart D R) :
    D.B ⊆ R.B := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨_,⟨_,chart.original z hz,rfl⟩,chart.vertices_eq z hz⟩

theorem strong_grid (D : ConeTest K) (f : Schedule D.τ) {lo hi : ℝ} {T : ℕ → PairLevel}
    (no : ¬ HasTrefoilHexagon K)
    (eqs : TestEquations K D.hw D.hs lo hi (fun l => (D.vary f l).S) D.C)
    (hT : ∀ n, T n ∈ levelsIn lo hi) (ctrl : GridControl K D.hw D.hs T D.C)
    (s : Finset ℕ) :
    ∃ (G : Time → PairLevel) (t : ℕ → Time) (r : ℕ → ℕ),
      Continuous G ∧ (∀ u i, G u i ∈ Icc lo hi) ∧
      (∀ n, (t n).val ∈ Ioo (0:ℝ) 1) ∧ r 0 = 0 ∧
      (∀ n ∈ s, r n = n) ∧ (∀ n, G (t n) = T (r n)) ∧
      ∀ C ⊆ D.sweep f G, IsCompact C → IsConnected C →
        (∃ q ∈ C, q.2 ∈ Covered K) →
        ∃ P ∈ Support.planes K, Prod.snd '' C ⊆ InSection K P := by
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
  refine ⟨G ∘ φ,t,r,cg.comp cφ,fun v => lg (φ v),interior,by simp [r],
    fun n hn => if_pos hn,fun n => (congrArg G (right n)).trans (hu n),?_⟩
  rintro C sub compact connected ⟨q,hq,covered⟩
  let V := Prod.snd '' C
  have cv : IsCompact V := compact.image continuous_snd
  have con : IsConnected V := connected.image _ continuous_snd.continuousOn
  have anchor : ∃ v ∈ V, v ∈ Covered K := ⟨q.2,mem_image_of_mem _ hq,covered⟩
  have lifts (v) (hv : v ∈ V) :
      ∃ a, ∃ z ∈ (D.vary f (G a)).S, vertices K D.w z.1 = v := by
    obtain ⟨y,hy,rfl⟩ := hv
    obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := sub hy
    exact ⟨φ y.1,z,hz,e⟩
  obtain ⟨B,count,thin,control⟩ := ctrl
  have casesV : ∀ v ∈ V, ∃ x : FrameBase D.τ, vertices K D.w x = v ∧ GoodRear K D.hw D.hs x ∧
      (¬ CollinearFrame K D.hw D.hs x → v ∈ Covered K) ∧
      (CollinearFrame K D.hw D.hs x → Completed K D.hw D.hs x ∧ AtMostOne K v ∧
        (v ∉ Covered K → v ∈ ⋃₀ B)) := by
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
  have cover : V \ Covered K ⊆ ⋃₀ B := by
    rintro v ⟨hv,bad⟩
    obtain ⟨x,_,_,noncol,line⟩ := casesV v hv
    exact (line (Classical.byContradiction (fun h => bad (noncol h)))).2.2 bad
  obtain ⟨P,p,inc⟩ := across_grid_frames (τ := D.τ) (hw := D.hw) (hs := D.hs) cv con anchor
    (by
      intro v hv
      obtain ⟨x,e,g,a,b⟩ := casesV v hv
      exact ⟨x,e,g,a,fun cf => ⟨(b cf).1,(b cf).2.1⟩⟩) B count thin cover
  refine ⟨P,p,?_⟩
  intro v hv j
  obtain ⟨a,z,_,rfl⟩ := lifts v hv
  exact ⟨vertices_mem K D.w z.1 j,inc _ hv j⟩

end
end Tame.Ray.Box
