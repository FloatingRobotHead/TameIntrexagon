module

public import CommonSigns

@[expose] public section

/-!
# Constancy of the order of the two frame arcs

Cut the knot at an off-section point. Increasing pairs in the closed
turn have compact image, hence define a closed order relation. On the
component, both frame starts lie away from the cut and are distinct,
so that the two closed orders cannot overlap.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {I : Set Space} {x a b : ℝ} {L : Set (Set Space)}
    {A : ScaleArray K L} {m n k : ℕ}

def orderPairs (K : Knot) (x : ℝ) : Set (Space × Space) :=
  (fun p : ℝ × ℝ => (K.curve p.1,K.curve p.2)) ''
    ((Icc x (x+1) ×ˢ Icc x (x+1)) ∩ {p | p.1 ≤ p.2})

theorem order_closed (K : Knot) (x : ℝ) : IsClosed (orderPairs K x) :=
  ((((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst continuous_snd))).image
      ((K.continuous.comp continuous_fst).prodMk (K.continuous.comp continuous_snd))).isClosed

theorem arc_order (off : K.curve x ∉ I) (h : a ≤ b)
    (arc : ∀ s ∈ Icc a b, K.curve s ∈ I) :
    (K.curve a,K.curve b) ∈ orderPairs K x := by
  let j : ℤ := ⌊a-x⌋
  have la : x ≤ a-j := by linarith only [show (j : ℝ) ≤ a-x from Int.floor_le _]
  have ra : a-j < x+1 := by linarith only [show a-x < (j : ℝ)+1 from Int.lt_floor_add_one _]
  have rb : b-j < x+1 := by
    by_contra! bad
    have on := arc (x+1+j) ⟨by linarith,by linarith⟩
    have e : K.curve (x+1+j) = K.curve (x+1) := by
      simpa only [mul_one] using K.periodic.int_mul j (x+1)
    rw [e,K.periodic] at on
    exact off on
  have eq (u : ℝ) : K.curve (u-j) = K.curve u := by
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := u) j
  exact ⟨(a-j,b-j),⟨⟨⟨la,ra.le⟩,⟨by dsimp; linarith,rb.le⟩⟩,sub_le_sub_right h _⟩,
    Prod.ext (eq a) (eq b)⟩

private theorem lift_unique {s t : ℝ} (hs : s ∈ Icc x (x+1)) (ht : t ∈ Icc x (x+1))
    (e : K.curve s = K.curve t) (ne : K.curve s ≠ K.curve x) : s = t := by
  have l : x < s := hs.1.lt_of_ne fun h => ne (congrArg _ h.symm)
  have r : s < x+1 := hs.2.lt_of_ne fun h => ne ((congrArg _ h).trans (K.periodic x))
  rcases lt_trichotomy s t with h|h|h
  · exact (knot_distinct K h (by linarith [ht.2]) e).elim
  · exact h
  exact (knot_distinct K h (by linarith [ht.1]) e.symm).elim

theorem unique_order {u v : Space} (hu : u ≠ K.curve x) (hv : v ≠ K.curve x)
    (uv : (u,v) ∈ orderPairs K x) (vu : (v,u) ∈ orderPairs K x) : u = v := by
  rcases uv with ⟨⟨a,b⟩,⟨⟨ha,hb⟩,ab⟩,e⟩
  rcases vu with ⟨⟨c,d⟩,⟨⟨hc,hd⟩,cd⟩,f⟩
  obtain ⟨ea,eb⟩ := Prod.mk.inj e
  obtain ⟨ec,ed⟩ := Prod.mk.inj f
  have ad := lift_unique ha hd (ea.trans ed.symm) (ea.symm ▸ hu)
  have bc := lift_unique hb hc (eb.trans ec.symm) (eb.symm ▸ hv)
  have eq : a = b := le_antisymm ab (bc.le.trans (cd.trans ad.ge))
  exact ea.symm.trans ((congrArg K.curve eq).trans eb)

theorem band_order (off : K.curve x ∉ A.I) (z : (A.test m n k).S) (rev : Bool)
    (band : Band K A.I (A.clock6 z) rev) :
    let v := ((A.test m n k).base z).val
    (if rev then (v 0,v 2) else (v 2,v 0)) ∈ orderPairs K x := by
  let t := A.clock6 z
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have ord : StrictMono t := fit.order
  have len : t 5 < t 0 + 1 := fit.width
  have aw := ord (by decide : (0 : Fin 6) < 3)
  have wa := (ord (by decide : (3 : Fin 6) < 5)).trans len
  cases rev
  · change (K.curve (t 3),K.curve (t 0)) ∈ orderPairs K x
    rw [← K.periodic (t 0)]
    change ∀ s ∈ Icc (t 3) (t 1 + 1), K.curve s ∈ A.I at band
    exact arc_order off wa.le fun s h =>
      band s ⟨h.1,h.2.trans (add_le_add_left (ord (by decide : (0 : Fin 6) < 1)).le _)⟩
  change ∀ s ∈ Icc (t 0) (t 4), K.curve s ∈ A.I at band
  exact arc_order off aw.le fun s h =>
    band s ⟨h.1,h.2.trans (ord (by decide : (3 : Fin 6) < 4)).le⟩

theorem fixed_order (same : A.I = A.J)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k))) :
    ∃ rev : Bool, ∀ z : (A.test m n k).S,
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      Band K A.I (A.clock6 z) rev := by
  obtain ⟨E⟩ : Nonempty (PlaneEquation A.P) := plane_equation (K := K) ⟨A.P,A.pin.listed⟩
  obtain ⟨z,_,i,_,_,sg,_⟩ := A.both (cell m n k) E 1 one_ne_zero
  rw [side_iff_access,access_curve] at sg
  obtain ⟨x,hx⟩ := sg.exists
  have off : K.curve x ∉ A.I := by
    intro on
    have p := A.pin.left.on_plane on
    rw [E.plane] at p
    change E.H (K.curve x) = E.d at p
    simp [p] at hx
  let D := A.test m n k
  let C := connectedComponent (A.b (cell m n k))
  let U (rev : Bool) : Set D.B :=
    {v | (if rev then (v.val 0,v.val 2) else (v.val 2,v.val 0)) ∈ orderPairs K x}
  have closed (r : Bool) : IsClosed (U r) := by
    have cont (i : Fin 4) : Continuous (fun v : D.B => v.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    cases r
    · exact (order_closed K x).preimage ((cont 2).prodMk (cont 0))
    · exact (order_closed K x).preimage ((cont 0).prodMk (cont 2))
  have surj (v : D.B) : ∃ z : D.S, D.base z = v := by
    rcases v.property with ⟨u,⟨w,hw,rfl⟩,e⟩
    exact ⟨⟨w,hw⟩,Subtype.ext e⟩
  have cover : C ⊆ U true ∪ U false := by
    intro v hv
    obtain ⟨z,rfl⟩ := surj v
    rcases record_bands same trim hv with h|h
    · exact Or.inr (band_order off z false h)
    · exact Or.inl (band_order off z true h)
  by_contra! bad
  obtain ⟨a,ha,na⟩ := bad false
  obtain ⟨b,hb,nb⟩ := bad true
  have ra := (record_bands same trim ha).resolve_left na
  have rb := (record_bands same trim hb).resolve_right nb
  obtain ⟨v,hv,vu,vw⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected C from isPreconnected_connectedComponent)
    _ _ (closed true) (closed false) cover ⟨_,ha,band_order off a true ra⟩
      ⟨_,hb,band_order off b false rb⟩
  obtain ⟨c,rfl⟩ := surj v
  have hi := A.pin.ends _ _ hv
  have f := ((A.control.marked _).reg.real c.val c.property).fit
  have ord : StrictMono (A.clock6 c) := f.order
  have lt := ord (by decide : (0 : Fin 6) < 3)
  have gt := (ord (by decide : (3 : Fin 6) < 5)).trans f.width
  apply knot_distinct K lt gt
  apply unique_order (x := x) _ _ vu vw
  · intro eq
    exact off (eq ▸ hi.1)
  intro eq
  exact off (eq ▸ (same.symm ▸ hi.2.2.1 : (D.base c).val 2 ∈ A.I))

end
end Tame.Ray.Box.Common
