module

public import TwoActive
public import PlaneSide

@[expose] public section

/-!
# One active position and one planar supporting contact

Choose a closed arc with rational endpoints about the supporting contact.
On a connected family of keys the first clock has at most two values.
For each value the fixed orientation of the arc support determines a
unique line. This proves the second exclusion of the fixed pentagon argument.
-/
namespace Tame.Ray.Box.Rear
open Set Topology Filter
noncomputable section
variable (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    {P : Set Space} (A : OrientedPlane P)

def sideArc (w : ℝ) (i j : Fin 4) (b : Bool) (I : Set ℝ) : Set (FrameBase τ) :=
  {x | clock w x j ∈ I ∧ vertices K w x j ∈ P ∧
    ∀ t ∈ I, 0 ≤ (if b then A.area (vertices K w x j - vertices K w x i)
      (K.curve t - vertices K w x i) else -A.area (vertices K w x j - vertices K w x i)
      (K.curve t - vertices K w x i))}

theorem sideArc_closed (w : ℝ) (i j : Fin 4) (b : Bool) {I : Set ℝ} (cI : IsClosed I) :
    IsClosed (sideArc (τ := τ) K A w i j b I) := by
  have cv (k) : Continuous fun x : FrameBase τ => vertices K w x k :=
    (continuous_apply k).comp (vertices_continuous K w)
  unfold sideArc
  simp only [setOf_and,setOf_forall]
  refine (cI.preimage (clock_continuous w j)).inter
    ((A.closed.preimage (cv j)).inter (isClosed_iInter fun t => isClosed_iInter fun _ => ?_))
  have ca := A.continuous_area ((cv j).sub (cv i)) ((continuous_const (y := K.curve t)).sub (cv i))
  cases b
  · exact isClosed_le continuous_const ca.neg
  exact isClosed_le continuous_const ca

theorem sideArc_cover (x : FrameBase τ) (i j : Fin 4) (hi : vertices K w x i ∈ P)
    (ne : vertices K w x i ≠ vertices K w x j)
    (weak : WeakPlaneSide K P (vertices K w x i) (clock w x j)) :
    ∃ (b : Bool) (u v : ℚ), x ∈ sideArc K A w i j b (Icc (u:ℝ) (v:ℝ)) := by
  rw [← clock_vertices K w x j] at ne
  obtain ⟨b,hb⟩ := A.oriented hi ne weak
  obtain ⟨r,s,⟨l,h⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hb
  obtain ⟨u,ru,ul⟩ := exists_rat_btwn l
  obtain ⟨v,hv,vs⟩ := exists_rat_btwn h
  refine ⟨b,u,v,⟨ul.le,hv.le⟩,?_,?_⟩
  · rw [← clock_vertices]
    exact hb.self_of_nhds.1
  intro t ht
  rw [← clock_vertices K w x j]
  exact (sub (show t ∈ Ioo r s from ⟨ru.trans_le ht.1,ht.2.trans_lt vs⟩)).2

/-- Two supporting contacts on this arc with the same first position
must give the same supporting line. -/
theorem sideArc_line {i j : Fin 4} {b : Bool} {I : Set ℝ} {x y : FrameBase τ}
    (hx : x ∈ sideArc K A w i j b I) (hy : y ∈ sideArc K A w i j b I)
    (base : vertices K w x i ∈ P) (ne : vertices K w x i ≠ vertices K w x j)
    (e : vertices K w x i = vertices K w y i) :
    vertices K w y j ∈ axisLine (vertices K w x i) (vertices K w x j - vertices K w x i) := by
  have xy := hx.2.2 _ hy.1
  have yx := hy.2.2 _ hx.1
  rw [clock_vertices] at xy
  rw [clock_vertices,← e,A.swap] at yx
  apply A.area_zero (A.diff base hx.2.1) (A.diff base hy.2.1) (sub_ne_zero.mpr ne.symm)
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at xy yx <;> linarith

theorem one_active_small (ht : 0 < τ) {S : Set (FrameBase τ)} {n : Bool → ℤ}
    (cs : IsCompact S) (win : S ⊆ qWindow K hw hs n)
    (on : ∀ x ∈ S, ∀ k, vertices K w x k ∈ through K (wz K hw hs x))
    {i j : Fin 4} (ij : ∀ x ∈ S, vertices K w x i ≠ vertices K w x j)
    (hi : ∀ x ∈ S, vertices K w x i ∈ K.activeImage P)
    {b : Bool} {I : Set ℝ} (side : S ⊆ sideArc K A w i j b I) :
    IsTotallyDisconnected (key K hw hs '' S) := by
  have e (x) (hx : x ∈ S) : axisLine (vertices K w x i)
      (vertices K w x j - vertices K w x i) = through K (wz K hw hs x) :=
    chord_line (on x hx i) (on x hx j) (ij x hx)
  have base (x) (hx : x ∈ S) := K.activeImage_subset A.closed (hi x hx)
  have lines (x) (hx : x ∈ S) : through K (wz K hw hs x) ⊆ P := by
    rw [← e x hx]
    exact in_plane ⟨A.H,A.d,A.plane⟩ (base x hx) (side hx).2.1
  apply small_of_countable_lines K hw hs ht cs on
  intro B sub cb ne conn
  obtain ⟨u,v,ends⟩ := active_clock_ends K hw hs cb ne conn (sub.trans win) A.closed
    (fun x h => lines x (sub h)) i (fun x h => hi x (sub h))
  let U := (fun x => clock w x i) '' B
  have cu : U.Countable := ((countable_singleton v).insert u).mono (show U ⊆ ({u,v} : Set ℝ) from by rintro _ ⟨x,hx,rfl⟩; exact ends x hx)
  letI : Countable U := cu.to_subtype
  have rep (t : U) : ∃ x ∈ B, clock w x i = t.val := t.property
  choose r hr er using rep
  let L (t : U) := through K (wz K hw hs (r t))
  refine ⟨range L,countable_range _,fun y hy => ?_⟩
  let t : U := ⟨_,mem_image_of_mem _ hy⟩
  refine ⟨t,?_⟩
  have hx := sub (hr t)
  have eq : vertices K w (r t) i = vertices K w y i := by
    rw [← clock_vertices,← clock_vertices,er]
  have other := sideArc_line K A (side hx) (side (sub hy)) (base _ hx) (ij _ hx) eq
  rw [e _ hx] at other
  have first : vertices K w y i ∈ through K (wz K hw hs (r t)) := eq ▸ on _ hx i
  exact (chord_line first other (ij y (sub hy))).symm.trans (e y (sub hy))

theorem one_active_planes_cover (ht : 0 < τ) (L : Set (Set Space)) (cl : L.Countable)
    (pl : ∀ P ∈ L, Nonempty (OrientedPlane P)) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ, (∀ k, vertices K w x k ∈ through K (wz K hw hs x)) →
        ∀ P ∈ L, ∀ i j : Fin 4, vertices K w x i ≠ vertices K w x j →
          vertices K w x i ∈ K.activeImage P →
          WeakPlaneSide K P (vertices K w x i) (clock w x j) → key K hw hs x ∈ ⋃₀ E := by
  letI : Countable L := cl.to_subtype
  let plane (p : L) := Classical.choice (pl _ p.property)
  let J := L × Fin 4 × Fin 4
  let I := J × ℕ × (Bool → ℤ) × Bool × ℚ × ℚ
  let S (u : I) := qWindow (τ := τ) K hw hs u.2.2.1 ∩
    {x | mark K hw hs x = 0} ∩
    {x | 1/((u.2.1:ℝ)+1) ≤ dist (vertices K w x u.1.2.1) (vertices K w x u.1.2.2)} ∩
    {x | vertices K w x u.1.2.1 ∈ K.activeImage u.1.1.val} ∩
    sideArc K (plane u.1.1) w u.1.2.1 u.1.2.2 u.2.2.2.1 (Icc (u.2.2.2.2.1:ℝ) (u.2.2.2.2.2:ℝ))
  let D (u : I) := key K hw hs '' S u
  refine ⟨range D,countable_range D,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    have cv (k) : Continuous (fun x : FrameBase τ => vertices K w x k) :=
      (continuous_apply k).comp (vertices_continuous K w)
    have cs : IsCompact (S u) := (((((qWindow_closed K hw hs _).inter
      (isClosed_eq (mark_cont K hw hs) continuous_const)).inter
      (isClosed_le continuous_const ((cv u.1.2.1).dist (cv u.1.2.2)))).inter
      ((K.activeImage_compact _).isClosed.preimage (cv u.1.2.1))).inter
      (sideArc_closed K (plane u.1.1) w _ _ _ isClosed_Icc)).isCompact
    refine ⟨cs.image (key_cont K hw hs),one_active_small K hw hs (plane u.1.1) ht cs
      (n := u.2.2.1) (fun _ h => h.1.1.1.1) (fun x h => (mark_zero K hw hs x).mp h.1.1.1.2)
      (i := u.1.2.1) (j := u.1.2.2) ?_ (fun _ h => h.1.2)
      (b := u.2.2.2.1) (I := Icc (u.2.2.2.2.1:ℝ) (u.2.2.2.2.2:ℝ)) (fun _ h => h.2)⟩
    intro x hx
    exact dist_pos.mp (lt_of_lt_of_le (show 0 < 1/((u.2.1:ℝ)+1) by positivity) hx.1.1.2)
  intro x on P hp i j ij hi hj
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (dist_pos.mpr ij)
  obtain ⟨n,hn⟩ := qWindow_cover K hw hs x
  let p : L := ⟨P,hp⟩
  obtain ⟨b,a,d,hd⟩ := sideArc_cover K (plane p) x i j
    (K.activeImage_subset (plane p).closed hi) ij hj
  let u : I := ((p,i,j),m,n,b,a,d)
  exact mem_sUnion.mpr ⟨D u,mem_range_self _,x,
    ⟨⟨⟨⟨hn,(mark_zero K hw hs x).mpr on⟩,hm.le⟩,hi⟩,hd⟩,rfl⟩

theorem one_active_cover (ht : 0 < τ) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ, (∀ k, vertices K w x k ∈ through K (wz K hw hs x)) →
        ∀ P ∈ Support.planes K, ∀ i j : Fin 4, vertices K w x i ≠ vertices K w x j →
          vertices K w x i ∈ K.activeImage P →
          WeakPlaneSide K P (vertices K w x i) (clock w x j) → key K hw hs x ∈ ⋃₀ E :=
  one_active_planes_cover K hw hs ht _ (Support.countable_planes K) (fun _ h => OrientedPlane.listed h)

end
end Tame.Ray.Box.Rear
