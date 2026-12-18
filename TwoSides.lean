module

public import PlaneSide
public import TwoActive

@[expose] public section

/-!
# Countably many lines supporting two planar contacts

Choose an increasing coordinate along the chord. Each other coordinate
is affine on the chord as a function of this coordinate. At each contact
the difference from that affine function has a weak sign on a neighborhood.
Two candidate chords with the same signs on a common pair of neighborhoods
would make their affine graphs cross twice. Thus the graphs agree.

The plane may vary from one chord to the next. No countable list of planes
is needed to obtain this countable list of lines.
-/
namespace Tame.Ray.Box.Rear
open Set Filter Topology TopologicalSpace
noncomputable section

def twoSideLines (K : Knot) : Set (Set Space) :=
  {L | ∃ (P : Set Space) (a b : ℝ), Nonempty (OrientedPlane P) ∧ K.curve a ≠ K.curve b ∧
    WeakPlaneSide K P (K.curve b) a ∧ WeakPlaneSide K P (K.curve a) b ∧
    L = axisLine (K.curve a) (K.curve b - K.curve a)}

namespace Sides
variable {K : Knot} {P : Set Space}

def sign (b : Bool) (z : ℝ) := if b then 0 ≤ z else z ≤ 0

/-- A local supporting condition holds with one weak sign for every
linear functional constant on the chord. Its restriction may vanish. -/
theorem transfer (A : OrientedPlane P) {X : Space} {t : ℝ} (hx : X ∈ P)
    (ne : X ≠ K.curve t) (h : WeakPlaneSide K P X t)
    (G : Space →ₗ[ℝ] ℝ) (c : ℝ) (gx : G X = c) (gt : G (K.curve t) = c) :
    ∃ b, ∀ᶠ s in 𝓝 t, sign b (G (K.curve s) - c) := by
  obtain ⟨b,hb⟩ := A.oriented hx ne h
  obtain ⟨F,ft,⟨C,hC,nc⟩,near⟩ := h
  let Y := K.curve t - X
  let V := C-X
  have ny : Y ≠ 0 := sub_ne_zero.mpr ne.symm
  have hy : A.H Y = 0 := A.diff hx near.self_of_nhds.1
  have hv : A.H V = 0 := A.diff hx hC
  have gy : G Y = 0 := by unfold Y; rw [map_sub,gt,gx,sub_self]
  have non : A.area Y V ≠ 0 := by
    intro z
    obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp (A.area_zero hy hv ny z)
    apply nc
    change F V = 0
    rw [← e,map_smul,show F Y = 0 from ft,smul_zero]
  let r := G V / A.area Y V
  have eq (Z : Space) (hz : A.H Z = 0) : G Z = A.area Y Z * r := by
    let D := A.area Y V • Z - A.area Y Z • V
    have hd : A.H D = 0 := by
      unfold D; rw [map_sub,map_smul,map_smul,hz,hv,smul_zero,smul_zero,sub_self]
    have zd : A.area Y D = 0 := by
      unfold D; rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
    obtain ⟨d,e⟩ := Submodule.mem_span_singleton.mp (A.area_zero hy hd ny zd)
    have g : G D = 0 := by rw [← e,map_smul,gy,smul_zero]
    unfold D at g
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at g
    unfold r
    rw [← mul_div_assoc,eq_div_iff non,mul_comm (G Z)]
    exact g
  rcases le_total 0 r with pos|neg
  · refine ⟨b,hb.mono fun s hs => ?_⟩
    rw [← gx,← map_sub,eq _ (A.diff hx hs.1)]
    cases b
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp hs.2) pos
    exact mul_nonneg hs.2 pos
  refine ⟨!b,hb.mono fun s hs => ?_⟩
  rw [← gx,← map_sub,eq _ (A.diff hx hs.1)]
  cases b
  · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonneg.mp hs.2) neg
  exact mul_nonpos_of_nonneg_of_nonpos hs.2 neg

def coord (k : Fin 3) : Space →ₗ[ℝ] ℝ where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slope (i k : Fin 3) (X Y : Space) : ℝ := (Y k - X k)/(Y i - X i)
def form (i k : Fin 3) (X Y : Space) := coord k - slope i k X Y • coord i

theorem form_apply (i k : Fin 3) (X Y Z : Space) :
    form i k X Y Z = Z k - slope i k X Y * Z i := rfl

theorem equal (i k : Fin 3) (X Y : Space) (lt : X i < Y i) :
    form i k X Y Y = form i k X Y X := by
  have eq : slope i k X Y * (Y i - X i) = Y k - X k := div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')
  rw [form_apply,form_apply]
  linarith

/-- If two lines on the real axis have the same oriented support tests
on two separated sets, their slopes and intercepts agree. -/
theorem cross {u v : Bool} {m n c d a b x y : ℝ}
    (ab : a < b) (ay : a < y) (xb : x < b) (xy : x < y)
    (ha : sign u ((m*a+c) - (n*a+d))) (hx : sign u ((n*x+d) - (m*x+c)))
    (hb : sign v ((m*b+c) - (n*b+d))) (hy : sign v ((n*y+d) - (m*y+c))) :
    m = n ∧ c = d := by
  have slopeEq : m = n := by
    rcases lt_trichotomy m n with l|e|g
    · cases u <;> cases v <;> simp [sign] at ha hx hb hy <;>
        linarith [mul_lt_mul_of_pos_right l (sub_pos.mpr ab),
          mul_lt_mul_of_pos_right l (sub_pos.mpr ay),
          mul_lt_mul_of_pos_right l (sub_pos.mpr xb),
          mul_lt_mul_of_pos_right l (sub_pos.mpr xy)]
    · exact e
    cases u <;> cases v <;> simp [sign] at ha hx hb hy <;>
      linarith [mul_lt_mul_of_pos_right g (sub_pos.mpr ab),
        mul_lt_mul_of_pos_right g (sub_pos.mpr ay),
        mul_lt_mul_of_pos_right g (sub_pos.mpr xb),
        mul_lt_mul_of_pos_right g (sub_pos.mpr xy)]
  refine ⟨slopeEq,?_⟩
  subst n
  cases u <;> simp [sign] at ha hx <;> linarith

def Tests (i : Fin 3) (u v : Fin 3 → Bool) (A B X Y : Space) : Prop :=
  A i < Y i ∧ X i < B i ∧ ∀ k,
    sign (u k) (form i k A B X - form i k A B A) ∧
    sign (v k) (form i k A B Y - form i k A B A)

theorem compare {i : Fin 3} {u v : Fin 3 → Bool} {A B X Y : Space}
    (ab : A i < B i) (xy : X i < Y i)
    (h : Tests i u v A B X Y) (g : Tests i u v X Y A B) :
    axisLine A (B-A) = axisLine X (Y-X) := by
  have eq (k) : slope i k A B = slope i k X Y ∧ form i k A B A = form i k X Y X := by
    have a : slope i k A B * A i + form i k A B A = A k := by rw [form_apply]; ring
    have b : slope i k A B * B i + form i k A B A = B k := by
      rw [← equal i k A B ab,form_apply]; ring
    have x : slope i k X Y * X i + form i k X Y X = X k := by rw [form_apply]; ring
    have y : slope i k X Y * Y i + form i k X Y X = Y k := by
      rw [← equal i k X Y xy,form_apply]; ring
    apply cross (u := u k) (v := v k) ab h.1 h.2.1 xy
    · rw [a,← sub_sub,← form_apply]; exact (g.2.2 k).1
    · rw [x,← sub_sub,← form_apply]; exact (h.2.2 k).1
    · rw [b,← sub_sub,← form_apply]; exact (g.2.2 k).2
    · rw [y,← sub_sub,← form_apply]; exact (h.2.2 k).2
  have belong (Z : Space) (hz : ∀ k, form i k X Y Z = form i k X Y X) :
      Z ∈ axisLine A (B-A) := by
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(Z i - A i)/(B i - A i),?_⟩
    ext k
    have e : form i k A B Z = form i k A B A := by
      rw [(eq k).2,← hz k,form_apply,form_apply,(eq k).1]
    rw [form_apply,form_apply] at e
    change (Z i - A i)/(B i - A i) * (B k - A k) = Z k - A k
    calc
      _ = slope i k A B * (Z i - A i) := by unfold slope; ring
      _ = _ := by linarith
  have ne : X ≠ Y := fun e => xy.ne (congrArg (fun z : Space => z i) e)
  exact (chord_line (belong X (fun _ => rfl)) (belong Y (fun k => equal i k X Y xy)) ne).symm

theorem local_tests (A : OrientedPlane P) {a b : ℝ}
    (ha : WeakPlaneSide K P (K.curve b) a) (hb : WeakPlaneSide K P (K.curve a) b)
    {i : Fin 3} (lt : K.curve a i < K.curve b i) :
    ∃ u v : Fin 3 → Bool, ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b),
      Tests i u v (K.curve a) (K.curve b) (K.curve q.1) (K.curve q.2) := by
  have mem (X : Space) (t : ℝ) (h : WeakPlaneSide K P X t) : K.curve t ∈ P := by
    obtain ⟨_,_,_,near⟩ := h
    exact near.self_of_nhds.1
  have ne : K.curve a ≠ K.curve b := fun e => lt.ne (congrArg (fun z : Space => z i) e)
  let G (k : Fin 3) := form i k (K.curve a) (K.curve b)
  choose u hu using fun k => transfer A (mem _ _ hb) ne.symm ha (G k) _
    (equal i k _ _ lt) rfl
  choose v hv using fun k => transfer A (mem _ _ ha) ne hb (G k) _ rfl (equal i k _ _ lt)
  have ci : Continuous (fun s : ℝ => K.curve s i) :=
    (coord i).continuous_of_finiteDimensional.comp K.continuous
  have f : ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b), K.curve a i < K.curve q.2 i :=
    (isOpen_lt continuous_const (ci.comp continuous_snd)).eventually_mem lt
  have g : ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b), K.curve q.1 i < K.curve b i :=
    (isOpen_lt (ci.comp continuous_fst) continuous_const).eventually_mem lt
  refine ⟨u,v,f.and (g.and (eventually_all.mpr fun k => ?_))⟩
  exact ((continuous_fst.continuousAt (x := (a,b))).eventually (hu k)).and
    ((continuous_snd.continuousAt (x := (a,b))).eventually (hv k))

abbrev Index := Fin 3 × (Fin 3 → Bool) × (Fin 3 → Bool) × ↥(countableBasis (ℝ × ℝ))

def lines (K : Knot) (j : Index) : Set (Set Space) :=
  {L | ∃ p ∈ j.2.2.2.val, K.curve p.1 j.1 < K.curve p.2 j.1 ∧
    (∀ q ∈ j.2.2.2.val, Tests j.1 j.2.1 j.2.2.1 (K.curve p.1) (K.curve p.2)
      (K.curve q.1) (K.curve q.2)) ∧
    L = axisLine (K.curve p.1) (K.curve p.2 - K.curve p.1)}

theorem lines_unique (K : Knot) (j : Index) : (lines K j).Subsingleton := by
  rintro _ ⟨p,hp,lt,tp,rfl⟩ _ ⟨q,hq,lt',tq,rfl⟩
  exact Sides.compare lt lt' (tp q hq) (tq p hp)

theorem lines_cover (A : OrientedPlane P) {a b : ℝ}
    (ha : WeakPlaneSide K P (K.curve b) a) (hb : WeakPlaneSide K P (K.curve a) b)
    {i : Fin 3} (lt : K.curve a i < K.curve b i) :
    axisLine (K.curve a) (K.curve b - K.curve a) ∈ ⋃ j, lines K j := by
  obtain ⟨u,v,h⟩ := local_tests A ha hb lt
  obtain ⟨U,hu,p,sub⟩ := (isBasis_countableBasis (ℝ × ℝ)).exists_closure_subset h
  exact mem_iUnion.mpr ⟨(i,u,v,⟨U,hu⟩),(a,b),p,lt,fun _ m => sub (subset_closure m),rfl⟩

end Sides

theorem countable_twoSideLines (K : Knot) : (twoSideLines K).Countable := by
  letI : Countable (countableBasis (ℝ × ℝ)) := (countable_countableBasis _).to_subtype
  apply (countable_iUnion (fun j => (Sides.lines_unique K j).countable)).mono
  rintro _ ⟨P,a,b,⟨A⟩,ne,ha,hb,rfl⟩
  have diff : ∃ i, K.curve a i ≠ K.curve b i := by
    by_contra! h
    exact ne (by ext i; exact h i)
  obtain ⟨i,hi⟩ := diff
  rcases hi.lt_or_gt with lt|gt
  · exact Sides.lines_cover A ha hb lt
  have first : K.curve a ∈ axisLine (K.curve b) (K.curve a - K.curve b) :=
    Submodule.subset_span (mem_singleton _)
  have second : K.curve b ∈ axisLine (K.curve b) (K.curve a - K.curve b) :=
    by simp [axisLine]
  rw [chord_line first second ne]
  exact Sides.lines_cover A hb ha gt

theorem two_sides_cover (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (ht : 0 < τ) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ, (∀ k, vertices K w x k ∈ through K (wz K hw hs x)) →
        ∀ (P : Set Space), Nonempty (OrientedPlane P) → ∀ i j : Fin 4,
          vertices K w x i ≠ vertices K w x j →
          WeakPlaneSide K P (vertices K w x j) (clock w x i) →
          WeakPlaneSide K P (vertices K w x i) (clock w x j) → key K hw hs x ∈ ⋃₀ E := by
  obtain ⟨E,ce,sm,cov⟩ := listed_lines_cover K hw hs ht (countable_twoSideLines K)
  refine ⟨E,ce,sm,fun x on P hp i j ij hi hj => cov x on ?_⟩
  refine ⟨P,clock w x i,clock w x j,hp,?_,?_,?_,?_⟩
  · simpa only [clock_vertices] using ij
  · simpa only [clock_vertices] using hi
  · simpa only [clock_vertices] using hj
  rw [clock_vertices,clock_vertices]
  exact (chord_line (on i) (on j) ij).symm

end
end Tame.Ray.Box.Rear
