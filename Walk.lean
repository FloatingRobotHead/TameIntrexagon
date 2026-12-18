module
public import EdgeLink

/-!
# The normalized edge link of a path or cycle
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Metric Function unitInterval
noncomputable section

def loopEq (b : Bool) (x y : I) : Prop :=
  x = y ∨ b = true ∧ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0)

def round (x : I) : ↥fullPlane.unit :=
  ⟨squareParam x.val,mem_univ _,by
    change ‖squareParam x.val‖ = 1
    simpa [mem_sphere,dist_zero_right] using squareParam_mem x.property⟩

theorem round_eq (x y : I) : round x = round y ↔ loopEq true x y := by
  have e : round 0 = round 1 := Subtype.ext squareParam_end
  have inj (s t : I) (hs : s ≠ 1) (ht : t ≠ 1) (h : round s = round t) : s = t :=
    Subtype.ext (squareParam_inj ⟨s.property.1,s.property.2.lt_of_ne fun k => hs (Subtype.ext k)⟩
      ⟨t.property.1,t.property.2.lt_of_ne fun k => ht (Subtype.ext k)⟩ (congrArg Subtype.val h))
  constructor
  · intro h
    by_cases hx : x = 1
    · subst x
      by_cases hy : y = 1
      · exact Or.inl hy.symm
      exact Or.inr ⟨rfl,.inr ⟨rfl,inj y 0 hy zero_ne_one (h.symm.trans e.symm)⟩⟩
    by_cases hy : y = 1
    · subst y
      exact Or.inr ⟨rfl,.inl ⟨inj x 0 hx zero_ne_one (h.trans e.symm),rfl⟩⟩
    exact Or.inl (inj _ _ hx hy h)
  rintro (rfl|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · rfl
  · exact e
  · exact e.symm

def arc (x : I) : ↥upperPlane.unit :=
  ⟨(max (-1 : ℝ) (min 1 (4*x.val-2)),min 1 (2-|4*x.val-2|)), by
    have hx := x.property.1
    have hy := x.property.2
    change 0 ≤ min 1 (2-|4*x.val-2|) ∧
      ‖(max (-1 : ℝ) (min 1 (4*x.val-2)),min 1 (2-|4*x.val-2|))‖ = 1
    rw [Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs]
    constructor <;> grind only [abs_eq_max_neg, max_def, min_def]⟩

theorem arc_eq (x y : I) : arc x = arc y ↔ loopEq false x y := by
  have inv (t : I) : (arc t).val.1 * (2 - (arc t).val.2) = 4*t.val-2 := by
    simp only [arc]
    rcases le_total (4*t.val-2) (-1) with h|h
    · rw [min_eq_right (by linarith : 4*t.val-2 ≤ 1),max_eq_left h,abs_of_nonpos (by linarith),
        min_eq_right (by linarith)]
      ring
    rcases le_total (4*t.val-2) 1 with u|u
    · rw [min_eq_right u,max_eq_right h,min_eq_left (by have := abs_le.mpr ⟨h,u⟩; linarith)]
      ring
    rw [min_eq_left u,max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_of_nonneg (by linarith),
        min_eq_right (by linarith)]
    ring
  simp only [loopEq,Bool.false_eq_true,false_and,or_false]
  refine ⟨fun h => Subtype.ext ?_,congrArg arc⟩
  have := inv x
  rw [h,inv] at this
  linarith

theorem arc_end (t : I) : (arc t).val.2 = 0 ↔ t = 0 ∨ t = 1 := by
  simp only [arc,Subtype.ext_iff]
  change _ ↔ t.val = 0 ∨ t.val = 1
  have := t.property.1
  have := t.property.2
  grind only [abs_eq_max_neg, max_def, min_def]

theorem arc_surj : Surjective arc := by
  rintro ⟨⟨x,y⟩,h⟩
  change 0 ≤ y ∧ ‖(x,y)‖ = 1 at h
  rw [Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs] at h
  rcases h with ⟨hy,h⟩
  have xy : (-1 ≤ x ∧ x ≤ 1 ∧ y = 1) ∨ (x = -1 ∧ y ≤ 1) ∨ (x = 1 ∧ y ≤ 1) := by grind only [abs_eq_max_neg, max_def, min_def]
  rcases xy with ⟨a,b,c⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨⟨(x+2)/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]; grind only [abs_eq_max_neg, max_def, min_def]
  · refine ⟨⟨y/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]; grind only [abs_eq_max_neg, max_def, min_def]
  · refine ⟨⟨1-y/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]; grind only [abs_eq_max_neg, max_def, min_def]


variable {V : Type} [DecidableEq V] {n : ℕ} {b : Bool} {S : Set (V → ℝ)}

def seg (u v : V) (t : I) (w : V) : ℝ :=
  (if u = w then 1-t.val else 0) + if v = w then t.val else 0

/-- A simple open or closed walk, with its successive geometric edges. -/
structure Walk (S : Set (V → ℝ)) (b : Bool) (n : ℕ) where
  pos : 0 < n
  u : Fin n → V
  v : Fin n → V
  single : ∀ i, u i ≠ v i
  starts : Injective u
  ends : Injective v
  joins : ∀ i j, v i = u j ↔ i.val+1 = j.val ∨ b = true ∧ i.val+1 = n ∧ j.val = 0
  directed : ∀ i j, v i = u j → v j ≠ u i
  realize : ∀ x, x ∈ S ↔ ∃ i t, seg (u i) (v i) t = x

namespace Walk

variable (L : Walk S b n)

def time (i : Fin n) (t : I) : I :=
  ⟨(i.val+t.val)/n,div_nonneg (add_nonneg (by positivity) t.property.1) (by positivity),
    (div_le_one (by exact_mod_cast Nat.zero_lt_of_lt i.isLt : (0:ℝ) < n)).mpr
      ((add_le_add_right t.property.2 _).trans (by exact_mod_cast i.isLt))⟩

theorem time_surj (hn : 0 < n) (t : I) : ∃ i : Fin n, ∃ s, time i s = t := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  rcases t.property.2.eq_or_lt with e|lt
  · let i : Fin n := ⟨n-1,by omega⟩
    refine ⟨i,1,Subtype.ext ?_⟩
    change (i.val+(1:ℝ))/n = t.val
    rw [e,div_eq_iff h.ne',one_mul]
    exact_mod_cast (show i.val + 1 = n from Nat.sub_add_cancel hn)
  let a := t.val*n
  have ha : 0 ≤ a := mul_nonneg t.property.1 h.le
  have ha' : a < n := (mul_lt_mul_of_pos_right lt h).trans_eq (one_mul _)
  let i : Fin n := ⟨⌊a⌋₊,(Nat.floor_lt ha).mpr ha'⟩
  refine ⟨i,⟨a-i.val,sub_nonneg.mpr (Nat.floor_le ha),by
    have h' : a < i.val + (1:ℝ) := Nat.lt_floor_add_one a
    linarith⟩,Subtype.ext ?_⟩
  change (i.val+(a-i.val))/(n:ℝ) = _
  rw [add_sub_cancel,div_eq_iff h.ne']

def point (p : Fin n × I) : ↥S :=
  ⟨seg (L.u p.1) (L.v p.1) p.2,(L.realize _).mpr ⟨_,_,rfl⟩⟩

theorem point_cont : Continuous L.point := by
  let f : Fin n → V → ℝ := fun i w => if L.u i = w then 1 else 0
  let g : Fin n → V → ℝ := fun i w => if L.v i = w then 1 else 0
  have cf : Continuous f := continuous_of_discreteTopology
  have cg : Continuous g := continuous_of_discreteTopology
  have ct : Continuous (fun p : Fin n × I => p.2.val) := continuous_subtype_val.comp continuous_snd
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_pi
  intro w
  refine (((continuous_apply w).comp (cf.comp continuous_fst)).mul
    ((continuous_const (y := (1:ℝ))).sub ct) |>.add (((continuous_apply w).comp (cg.comp continuous_fst)).mul ct)).congr ?_
  intro p
  simp [point,seg,f,g,ite_mul]

theorem point_surj : Surjective L.point := by
  intro x
  obtain ⟨i,t,h⟩ := (L.realize _).mp x.property
  exact ⟨(i,t),Subtype.ext h⟩

theorem point_eq (i j : Fin n) (t s : I) :
    L.point (i,t) = L.point (j,s) ↔
      i = j ∧ t = s ∨ (L.v i = L.u j ∧ t = 1 ∧ s = 0) ∨ (L.v j = L.u i ∧ s = 1 ∧ t = 0) := by
  constructor
  · intro h
    have he : seg (L.u i) (L.v i) t = seg (L.u j) (L.v j) s := congrArg Subtype.val h
    by_cases ij : i = j
    · subst j
      refine Or.inl ⟨rfl,Subtype.ext ?_⟩
      simpa [seg,L.single i] using congrFun he (L.v i)
    have uu : L.u i ≠ L.u j := mt (@L.starts i j) ij
    have vv : L.v i ≠ L.v j := mt (@L.ends i j) ij
    right
    by_cases e : L.v i = L.u j
    · have d := L.directed i j e
      left
      refine ⟨e,Subtype.ext ?_,Subtype.ext ?_⟩
      · have := congrFun he (L.u i)
        simp [seg,(L.single i).symm,uu.symm,d] at this
        change t.val = 1
        linarith
      · simpa [seg,L.single j,vv,d.symm] using (congrFun he (L.v j)).symm
    have z : t.val = 0 := by simpa [seg,L.single i,(Ne.symm e),vv.symm] using congrFun he (L.v i)
    have z' : s.val = 1 := by
      have := congrFun he (L.u j)
      simp [seg,uu,e,(L.single j).symm] at this
      linarith
    have d : L.v j = L.u i := by
      by_contra d
      simpa [seg,z,d,uu.symm,(L.single i).symm] using congrFun he (L.u i)
    exact Or.inr ⟨d,Subtype.ext z',Subtype.ext z⟩
  rintro (⟨rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩)
  · rfl
  · apply Subtype.ext
    ext v
    simp [point,seg,e]
  · apply Subtype.ext
    ext v
    simp [point,seg,e]

end Walk


namespace Walk

theorem time_zero (i : Fin n) (t : I) : time i t = 0 ↔ i.val = 0 ∧ t = 0 := by
  have h : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [Subtype.ext_iff]
  change (i.val+t.val)/(n:ℝ) = 0 ↔ _
  rw [div_eq_zero_iff,or_iff_left h.ne']
  have ht := t.property.1
  have hi : (0:ℝ) ≤ i.val := by positivity
  constructor
  · intro e
    exact ⟨by exact_mod_cast (show (i.val:ℝ) = 0 by linarith),Subtype.ext (show t.val = 0 by linarith)⟩
  rintro ⟨e,rfl⟩
  simp [e]

theorem time_one (i : Fin n) (t : I) : time i t = 1 ↔ i.val + 1 = n ∧ t = 1 := by
  have h : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [Subtype.ext_iff]
  change (i.val+t.val)/(n:ℝ) = 1 ↔ _
  rw [div_eq_iff h.ne',one_mul]
  have ht := t.property.2
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  constructor
  · intro e
    exact ⟨by exact_mod_cast (show (i.val:ℝ)+1 = n by linarith),Subtype.ext (show t.val = 1 by linarith)⟩
  rintro ⟨e,rfl⟩
  change i.val + (1:ℝ) = _
  exact_mod_cast e

theorem time_same (i j : Fin n) (t s : I) :
    time i t = time j s ↔
      i = j ∧ t = s ∨ (i.val+1 = j.val ∧ t = 1 ∧ s = 0) ∨ (j.val+1 = i.val ∧ s = 1 ∧ t = 0) := by
  have h : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [Subtype.ext_iff]
  change (i.val+t.val)/(n:ℝ) = (j.val+s.val)/(n:ℝ) ↔ _
  rw [div_left_inj' h.ne']
  have a := t.property.1
  have c := t.property.2
  have d := s.property.1
  have f := s.property.2
  constructor
  · intro e
    rcases lt_trichotomy i.val j.val with l|l|l
    · have u : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast l
      exact .inr (.inl ⟨by exact_mod_cast (show (i.val:ℝ)+1 = j.val by linarith),
        Subtype.ext (show t.val = 1 by linarith),Subtype.ext (show s.val = 0 by linarith)⟩)
    · have u : i = j := Fin.ext l
      subst j
      exact .inl ⟨rfl,Subtype.ext (by linarith)⟩
    have u : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast l
    exact .inr (.inr ⟨by exact_mod_cast (show (j.val:ℝ)+1 = i.val by linarith),
      Subtype.ext (show s.val = 1 by linarith),Subtype.ext (show t.val = 0 by linarith)⟩)
  rintro (⟨rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩)
  · rfl
  · simp [← e]
  · simp [← e]

variable (L : Walk S b n)

theorem aligned (i j : Fin n) (t s : I) :
    L.point (i,t) = L.point (j,s) ↔ loopEq b (time i t) (time j s) := by
  rw [L.point_eq,L.joins,L.joins,loopEq,time_same,time_zero,time_zero,time_one,time_one]
  tauto

theorem model {Y : Type} [TopologicalSpace Y] [T2Space Y] (q : I → Y) (cq : Continuous q)
    (sq : Surjective q) (eq : ∀ x y, q x = q y ↔ loopEq b x y) :
    ∃ e : ↥S ≃ₜ Y, ∀ i t, e (L.point (i,t)) = q (time i t) := by
  have ci : Continuous (fun i : Fin n => (i.val:ℝ)) := continuous_of_discreteTopology
  have ct : Continuous fun p : Fin n × I => time p.1 p.2 :=
    (((ci.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)).div_const _).subtype_mk _
  let f : C(Fin n × I,Y) := ⟨_,cq.comp ct⟩
  have ker (p r : Fin n × I) : L.point p = L.point r ↔ f p = f r :=
    (L.aligned p.1 r.1 p.2 r.2).trans (eq _ _).symm
  let P : C(Fin n × I,↥S) := ⟨L.point,L.point_cont⟩
  have h : IsQuotientMap P := L.point_cont.isClosedMap.isQuotientMap L.point_cont L.point_surj
  have fac : FactorsThrough f P := fun _ _ e => (ker _ _).mp e
  let g := h.lift f fac
  have hg (p) : g (L.point p) = f p := DFunLike.congr_fun (h.lift_comp f fac) p
  have bij : Bijective g := by
    constructor
    · intro x y ex
      obtain ⟨p,rfl⟩ := L.point_surj x
      obtain ⟨r,rfl⟩ := L.point_surj y
      rw [hg,hg] at ex
      exact (ker _ _).mpr ex
    intro y
    obtain ⟨s,rfl⟩ := sq y
    obtain ⟨i,t,rfl⟩ := time_surj L.pos s
    exact ⟨_,hg (i,t)⟩
  letI : CompactSpace ↥S := isCompact_univ_iff.mp (L.point_surj.range_eq ▸ isCompact_range L.point_cont)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) g.continuous,
    fun i t => hg (i,t)⟩

end Walk


theorem Walk.circle (L : Walk S true n) : Nonempty (↥S ≃ₜ ↥fullPlane.unit) := by
  have c : Continuous round := (squareParam_cont.comp continuous_subtype_val).subtype_mk _
  have s : Surjective round := by
    intro x
    obtain ⟨t,h,ht⟩ := squareParam_surj
      ⟨x.val,by rw [mem_sphere,dist_zero_right]; exact x.property.2⟩
    exact ⟨⟨t,h⟩,Subtype.ext ht⟩
  obtain ⟨e,_⟩ := L.model round c s round_eq
  exact ⟨e⟩

theorem Walk.interval (L : Walk S false n) :
    ∃ e : ↥S ≃ₜ ↥upperPlane.unit, ∀ i t, (e (L.point (i,t))).val.2 = 0 ↔
      (i.val = 0 ∧ t = 0) ∨ (i.val + 1 = n ∧ t = 1) := by
  have c : Continuous arc := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous fun t : I =>
      (max (-1 : ℝ) (min 1 (4*t.val-2)),min 1 (2-|4*t.val-2|))
    fun_prop
  obtain ⟨e,he⟩ := L.model arc c arc_surj arc_eq
  refine ⟨e,fun i t => ?_⟩
  rw [he,arc_end,Walk.time_zero,Walk.time_one]

variable [Fintype V] {K : Tower.Complex V} {D : Set ↥K.points}

/-- Only ordered lists of adjacent vertices are supplied as link data.
For a path, the boundary sublink consists of the first and last vertices. -/
structure WalkLinks (K : Tower.Complex V) (D : Set ↥K.points) : Prop where
  closedFace : ∀ x y : ↥K.points, x ∈ D → (∀ v, x.val v = 0 → y.val v = 0) → y ∈ D
  link : ∀ i w : V, i ≠ w → (cone K i w).Nonempty →
    ((∀ x ∈ D, x.val i = 0 ∨ x.val w = 0) ∧
      ∃ m, Nonempty (Walk (normalized K i w) true m)) ∨
    (∃ m, ∃ L : Walk (normalized K i w) false m, ∀ j t,
      (⟨(L.point (j,t)).val,(L.point (j,t)).property.1⟩ : ↥(cone K i w)) ∈ coneBoundary D i w ↔
        (j.val = 0 ∧ t = 0) ∨ (j.val + 1 = m ∧ t = 1))

theorem WalkLinks.links (H : WalkLinks K D) : EdgeLinks K D where
  closedFace := H.closedFace
  link i w ne h := by
    rcases H.link i w ne h with ⟨ho,m,⟨L⟩⟩|⟨m,L,hL⟩
    · exact Or.inl ⟨ho,L.circle⟩
    obtain ⟨e,he⟩ := L.interval
    refine Or.inr ⟨e,?_⟩
    intro x
    obtain ⟨⟨j,t⟩,rfl⟩ := L.point_surj x
    exact (hL j t).trans (he j t).symm

theorem WalkLinks.charts (H : WalkLinks K D) : EdgeCharts K D := H.links.charts

end
end WeakSakuma.Frontier
