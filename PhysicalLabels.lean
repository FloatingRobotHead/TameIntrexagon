module

public import IntervalReduction

@[expose] public section

/-! The plane of a four-point frame depends only on its physical vertices.
This lets the labels descend even when the parameter lifts are disconnected. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {S : Set (TestPoint τ)}

/-- In the collinear case the interior condition is intrinsic to each physical
vertex, since activity is independent of the chosen clock lift. -/
theorem Attached.of_vertices_eq {x y : FrameBase τ} {P : Set Space}
    (ap : Attached K hw hs x P) (e : vertices K w x = vertices K w y) :
    Attached K hw hs y P := by
  have a : Carries K w y P := by
    unfold Carries
    rw [← e]
    exact ap.onFrame
  refine ⟨ap.plane,a,?_⟩
  intro cy i
  have cx : CollinearFrame K hw hs x := by
    intro j
    rw [wz_line]
    change vertices K w x j ∈ axisLine (vertices K w x 2) (vertices K w x 3 - vertices K w x 2)
    rw [e]
    have t := cy j
    rw [wz_line] at t
    exact t
  have ina : vertices K w x i ∉ K.activeImage P := by
    rw [← clock_vertices,K.curve_mem_activeImage_iff,K.activeTimes_eq ap.plane.closed]
    exact fun h => h.2 (ap.flat cx i)
  by_contra fail
  apply ina
  rw [e, ← clock_vertices,K.curve_mem_activeImage_iff,K.activeTimes_eq ap.plane.closed]
  refine ⟨?_,fail⟩
  rw [mem_preimage,clock_vertices]
  exact a i

theorem physical_labels (hc : IsCompact S) (lab : Labelled K hw hs S)
    (good : ∀ z ∈ S, GoodRear K hw hs z.1) (fits : ∀ z ∈ S, HasFit K (timesOf hw hs z))
    (no : ¬ HasTrefoilHexagon K) :
    let B := vertices K w '' (Prod.fst '' S)
    ∃ f : B → Set Space, IsLocallyConstant f ∧ (range f).Finite ∧
      (∀ x : B, f x ∈ Support.planes K) ∧
      ∀ z ∈ S, ∀ x : B, vertices K w z.1 = x.val →
        (∀ i, K.curve (timesOf hw hs z i) ∈ f x) ∧ SparseSix K (timesOf hw hs z) (f x) := by
  intro B
  let A := Prod.fst '' S
  obtain ⟨f,lc,fin,att,sp,_⟩ := lab
  let g : A → B := fun y => ⟨vertices K w y.val,mem_image_of_mem _ y.property⟩
  have cg : Continuous g := ((vertices_continuous K w).comp continuous_subtype_val).subtype_mk _
  have surj : Function.Surjective g := by
    rintro ⟨v,y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  have qsurj := surj
  choose b hb using qsurj
  have goodA (x : A) : GoodRear K hw hs x.val := by
    obtain ⟨z,hz,ez⟩ := x.property
    rw [← ez]
    exact good z hz
  let F (x : B) := f (b x)
  have eq (x : A) : F (g x) = f x := by
    have e : vertices K w (b (g x)).val = vertices K w x.val := congrArg Subtype.val (hb (g x))
    exact ((att _).of_vertices_eq e).unique (att x) (goodA x)
  letI : CompactSpace A := isCompact_iff_compactSpace.mp (hc.image continuous_fst)
  have loc : IsLocallyConstant F := by
    have q := cg.isClosedMap.isQuotientMap cg surj
    intro U
    rw [← q.isOpen_preimage,← Set.preimage_comp,show F ∘ g = f from funext eq]
    exact lc U
  refine ⟨F,loc,fin.subset (by rintro _ ⟨x,rfl⟩; exact mem_range_self (b x)),?_,?_⟩
  · suffices listed : ∀ y : A, f y ∈ Support.planes K from fun x => listed (b x)
    rintro ⟨y,⟨z,hz,rfl⟩⟩
    let v : A := ⟨z.1,mem_image_of_mem _ hz⟩
    have ap := att v
    by_cases cf : CollinearFrame K hw hs z.1
    · exact ap.listed_of_collinear (good z hz) cf
    obtain ⟨P,hP,on⟩ := listed_of_fit (x := z.1) (a := z.2.1) (b := z.2.2.1) no (fits z hz) cf
    have ee : f v = P := ap.unique ⟨plane_of_listed hP,on,fun h => (cf h).elim⟩ (good z hz)
    change f v ∈ Support.planes K
    rw [ee]
    exact hP
  · intro z hz x ex
    let v : A := ⟨z.1,mem_image_of_mem _ hz⟩
    have e : g v = x := Subtype.ext ex
    rw [← e,eq]
    exact sp ⟨z,hz⟩

end
end Tame.Ray.Box
