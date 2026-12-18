module

public import Tame.SupportPlanes
public import RearBad

@[expose] public section

/-!
# Two active frame contacts on a listed plane

Restrict the two starting distance coordinates to real intervals of length
one half. On these pieces equal keys force equal real distance coordinates
at all four clocks. A cut at a time outside the plane therefore separates
the key images of the two closed halves of a compact family.

Consequently, over a connected set of keys an active clock can occur only
at the two ends of its range. Two active clocks leave only finitely many
lines. This argument allows straight subarcs on any of those lines.
-/
namespace Tame.Ray.Box.Rear
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)

/-- Both starting coordinates use a single real lift on this piece. -/
def qWindow (n : Bool → ℤ) : Set (FrameBase τ) :=
  {x | ∀ b, lineCoordinate K.curve (through K (wz K hw hs x)) (start x b) ∈
    Icc ((n b : ℝ)/2) ((n b : ℝ)/2 + 1/2)}

theorem qWindow_closed (n : Bool → ℤ) : IsClosed (qWindow (τ := τ) K hw hs n) := by
  unfold qWindow
  rw [setOf_forall]
  exact isClosed_iInter fun b => isClosed_Icc.preimage
    (wz_coordinate_continuous K hw hs (start_continuous b))

theorem qWindow_cover (x : FrameBase τ) : ∃ n, x ∈ qWindow K hw hs n := by
  let q (b : Bool) := lineCoordinate K.curve (through K (wz K hw hs x)) (start x b)
  refine ⟨fun b => ⌊2 * q b⌋, fun b => ?_⟩
  change (⌊2 * q b⌋ : ℝ)/2 ≤ q b ∧ q b ≤ (⌊2 * q b⌋ : ℝ)/2 + 1/2
  constructor
  · linarith [Int.floor_le (2 * q b)]
  · linarith [Int.lt_floor_add_one (2 * q b)]

theorem clock_eq_of_key {n : Bool → ℤ} {x y : FrameBase τ}
    (hx : x ∈ qWindow K hw hs n) (hy : y ∈ qWindow K hw hs n)
    (e : key K hw hs x = key K hw hs y) (i : Fin 4) :
    lineCoordinate K.curve (through K (wz K hw hs x)) (clock w x i) =
    lineCoordinate K.curve (through K (wz K hw hs x)) (clock w y i) := by
  have line : through K (wz K hw hs x) = through K (wz K hw hs y) :=
    lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
      (axisLine_closed _ _) (axisLine_nonempty _ _) (Prod.mk.inj e).1
  let q := lineCoordinate K.curve (through K (wz K hw hs x))
  have same (b : Bool) : q (start x b) = q (start y b) ∧
      q (start x b + gap w x b) = q (start y b + gap w y b) := by
    have p : pair K hw hs x b = pair K hw hs y b := by
      cases b
      · exact congrArg (fun z : Data => z.2.2.1) e
      · exact congrArg (fun z : Data => z.2.2.2) e
    unfold pair growth increase at p
    rw [← line] at p
    obtain ⟨a,d⟩ := Prod.mk.inj p
    have xx := hx b
    have yy := hy b
    rw [← line] at yy
    have eq : q (start x b) = q (start y b) := by
      refine within K id strictMono_id (fun _ => rfl) (a := q (start x b)) (b := q (start y b)) ?_ ?_ a
      · unfold q; linarith [xx.2,yy.1]
      · unfold q; linarith [yy.2,xx.1]
    refine ⟨eq,?_⟩
    change q (start x b + gap w x b) - q (start x b) =
        q (start y b + gap w y b) - q (start y b) at d
    rw [eq] at d
    exact sub_left_inj.mp d
  fin_cases i
  · exact (same false).1
  · exact (same false).2
  · exact (same true).1
  · exact (same true).2

/-- The same conclusion holds for any closed set containing the lines. -/
theorem active_clock_ends {A : Set (FrameBase τ)} {n : Bool → ℤ} {P : Set Space}
    (hc : IsCompact A) (hne : A.Nonempty) (conn : IsPreconnected (key K hw hs '' A))
    (win : A ⊆ qWindow K hw hs n) (cp : IsClosed P)
    (lines : ∀ x ∈ A, through K (wz K hw hs x) ⊆ P)
    (i : Fin 4) (act : ∀ x ∈ A, vertices K w x i ∈ K.activeImage P) :
    ∃ a b : ℝ, ∀ x ∈ A, clock w x i ∈ ({a,b} : Set ℝ) := by
  let f := fun x : FrameBase τ => clock w x i
  have cf : Continuous f := clock_continuous w i
  obtain ⟨u,hu,low⟩ := hc.exists_isMinOn hne cf.continuousOn
  obtain ⟨v,hv,high⟩ := hc.exists_isMaxOn hne cf.continuousOn
  have ac (z) (hz : z ∈ A) : K.curve (f z) ∈ P ∧ f z ∉ interior (K.curve ⁻¹' P) := by
    change f z ∈ (K.curve ⁻¹' P) \ interior (K.curve ⁻¹' P)
    rw [← K.activeTimes_eq cp,← K.curve_mem_activeImage_iff]
    unfold f
    rw [clock_vertices]
    exact act z hz
  have sub : Ioo (f u) (f v) ⊆ K.curve ⁻¹' P := by
    intro r hr
    let U := key K hw hs '' {x ∈ A | f x ≤ r}
    let V := key K hw hs '' {x ∈ A | r ≤ f x}
    have cU : IsClosed U := ((hc.inter_right (isClosed_le cf continuous_const)).image
      (key_cont K hw hs)).isClosed
    have cV : IsClosed V := ((hc.inter_right (isClosed_le continuous_const cf)).image
      (key_cont K hw hs)).isClosed
    have cov : key K hw hs '' A ⊆ U ∪ V := by
      rintro _ ⟨x,hx,rfl⟩
      rcases le_total (f x) r with h|h
      · exact Or.inl ⟨x,⟨hx,h⟩,rfl⟩
      exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
    obtain ⟨_,_,⟨x,⟨hx,l⟩,ex⟩,⟨y,⟨hy,h⟩,ey⟩⟩ :=
      isPreconnected_closed_iff.mp conn U V cU cV cov
        ⟨_,mem_image_of_mem _ hu,u,⟨hu,hr.1.le⟩,rfl⟩
        ⟨_,mem_image_of_mem _ hv,v,⟨hv,hr.2.le⟩,rfl⟩
    rcases l.eq_or_lt with e|lt
    · rw [← e]; exact (ac x hx).1
    have q := clock_eq_of_key K hw hs (win hx) (win hy) (ex.trans ey.symm) i
    have lift := (lineCoordinate_properties (L := through K (wz K hw hs x)) K.continuous
      (axisLine_closed _ _) (axisLine_nonempty _ _)
      (off_axis K _ _ (unit_dir (wz K hw hs x)))).2.2.2
    exact lines x hx ((lift (f x) (f y) (lt.trans_le h)).mp q r ⟨l,h⟩)
  refine ⟨f u,f v,fun x hx => ?_⟩
  rcases (show f u ≤ f x from low hx).eq_or_lt with e|l
  · exact Or.inl e.symm
  rcases (show f x ≤ f v from high hx).eq_or_lt with e|h
  · exact Or.inr e
  exact ((ac x hx).2 (interior_maximal sub isOpen_Ioo ⟨l,h⟩)).elim

/-- A countable prescribed line list need not consist of straight subarcs. -/
theorem listed_lines_cover (ht : 0 < τ) {L : Set (Set Space)} (cl : L.Countable) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ, (∀ k, vertices K w x k ∈ through K (wz K hw hs x)) →
        through K (wz K hw hs x) ∈ L → key K hw hs x ∈ ⋃₀ E := by
  let T := L ∩ range (through K)
  letI : Countable T := (cl.mono (show T ⊆ L from inter_subset_left)).to_subtype
  have rep (j : T) : ∃ l, through K l = j.val := j.property.2
  choose P hP using rep
  let D (q : T × ℤ × ℤ) := bad K (P q.1) q.2.1 q.2.2
  refine ⟨range D,countable_range D,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact bad_small K _ _ _
  intro x on hl
  let j : T := ⟨_,hl,mem_range_self _⟩
  have eq : through K (wz K hw hs x) = through K (P j) := (hP j).symm
  obtain ⟨n,hn⟩ := pair_on K hw hs ht x (P j) eq on false
  obtain ⟨m,hm⟩ := pair_on K hw hs ht x (P j) eq on true
  refine mem_sUnion.mpr ⟨D (j,n,m),mem_range_self _,congrArg lineCode eq,?_,hn,hm⟩
  change (mark K hw hs x, mark K hw hs x • (K.curve x.1.1.val,x.1.2.val,(x.2 false).val,(x.2 true).val)) = (0 : ℝ × (Space × ℝ × ℝ × ℝ))
  rw [(mark_zero K hw hs x).mpr on,zero_smul]
  rfl

/-- It suffices to make the lines countable separately over each connected
compact set of keys. -/
theorem small_of_countable_lines (ht : 0 < τ) {S : Set (FrameBase τ)} (cs : IsCompact S)
    (on : ∀ x ∈ S, (∀ k, vertices K w x k ∈ through K (wz K hw hs x)))
    (few : ∀ A ⊆ S, IsCompact A → A.Nonempty → IsPreconnected (key K hw hs '' A) →
      ∃ L : Set (Set Space), L.Countable ∧ ∀ x ∈ A, through K (wz K hw hs x) ∈ L) :
    IsTotallyDisconnected (key K hw hs '' S) := by
  intro T sub conn x hx y hy
  have ck := key_cont (τ := τ) K hw hs
  have c : closure T ⊆ key K hw hs '' S := closure_minimal sub (cs.image ck).isClosed
  let A := S ∩ key K hw hs ⁻¹' closure T
  have ca : IsCompact A := cs.inter_right (isClosed_closure.preimage ck)
  have im : key K hw hs '' A = closure T := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ h => h.2) ?_
    intro z hz
    obtain ⟨a,ha,rfl⟩ := c hz
    exact ⟨a,⟨ha,hz⟩,rfl⟩
  have co : IsConnected (key K hw hs '' A) := by
    rw [im]
    exact (show IsConnected T from ⟨⟨x,hx⟩,conn⟩).closure
  obtain ⟨L,cl,lines⟩ := few A inter_subset_left ca (image_nonempty.mp co.nonempty)
    co.isPreconnected
  obtain ⟨E,ce,small,cov⟩ := listed_lines_cover K hw hs ht cl
  letI : Countable E := ce.to_subtype
  have thin : (key K hw hs '' A).Subsingleton := by
    apply Continuation.subsingleton_of_countable_cover (fun u : E => u.val)
      (fun u => (small _ u.property).1.isClosed)
      (fun u U h s => (small _ u.property).2 U s h.isPreconnected) (ca.image ck) co
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨u,hu,mem⟩ := mem_sUnion.mp (cov a (on a ha.1) (lines a ha))
    exact ⟨⟨u,hu⟩,mem⟩
  rw [im] at thin
  exact thin (subset_closure hx) (subset_closure hy)

theorem in_plane {P : Set Space} (hp : ∃ (H : Space →L[ℝ] ℝ) (d : ℝ), P = {x | H x = d})
    {X Y : Space} (hx : X ∈ P) (hy : Y ∈ P) : axisLine X (Y-X) ⊆ P := by
  obtain ⟨H,d,rfl⟩ := hp
  change H X = d at hx
  change H Y = d at hy
  intro Z hz
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hz
  change H Z = d
  have e : H Z - H X = 0 := by
    rw [← map_sub,← hr,map_smul,map_sub,hx,hy,sub_self,smul_zero]
  exact (sub_eq_zero.mp e).trans hx

theorem two_active_small (ht : 0 < τ) {S : Set (FrameBase τ)} {n : Bool → ℤ}
    (cs : IsCompact S) (win : S ⊆ qWindow K hw hs n)
    (on : ∀ x ∈ S, ∀ k, vertices K w x k ∈ through K (wz K hw hs x))
    {P : Set Space} (hp : ∃ (H : Space →L[ℝ] ℝ) (d : ℝ), P = {x | H x = d})
    {i j : Fin 4} (ij : ∀ x ∈ S, vertices K w x i ≠ vertices K w x j)
    (hi : ∀ x ∈ S, vertices K w x i ∈ K.activeImage P)
    (hj : ∀ x ∈ S, vertices K w x j ∈ K.activeImage P) :
    IsTotallyDisconnected (key K hw hs '' S) := by
  have e (x) (hx : x ∈ S) : axisLine (vertices K w x i)
      (vertices K w x j - vertices K w x i) = through K (wz K hw hs x) :=
    chord_line (on x hx i) (on x hx j) (ij x hx)
  have cp : IsClosed P := by
    obtain ⟨H,d,rfl⟩ := hp
    exact isClosed_eq H.continuous continuous_const
  have lines (x) (hx : x ∈ S) : through K (wz K hw hs x) ⊆ P := by
    rw [← e x hx]
    exact in_plane hp (K.activeImage_subset cp (hi x hx)) (K.activeImage_subset cp (hj x hx))
  apply small_of_countable_lines K hw hs ht cs on
  intro A sub ca ne conn
  obtain ⟨a,b,ab⟩ := active_clock_ends K hw hs ca ne conn (sub.trans win) cp
    (fun x h => lines x (sub h)) i (fun x h => hi x (sub h))
  obtain ⟨c,d,cd⟩ := active_clock_ends K hw hs ca ne conn (sub.trans win) cp
    (fun x h => lines x (sub h)) j (fun x h => hj x (sub h))
  let f (p : ℝ × ℝ) := axisLine (K.curve p.1) (K.curve p.2 - K.curve p.1)
  have cab : ({a,b} : Set ℝ).Countable := (countable_singleton b).insert a
  have ccd : ({c,d} : Set ℝ).Countable := (countable_singleton d).insert c
  refine ⟨_,(cab.prod ccd).image f,fun x hx => ⟨(clock w x i,clock w x j),⟨ab x hx,cd x hx⟩,?_⟩⟩
  simp only [f,clock_vertices]
  exact e x (sub hx)

/-- One countable family covers all choices of two distinct active positions
in any prescribed countable list of planes. No separation of the remaining
two positions or existence of additional ray hits is required. -/
theorem two_active_planes_cover (ht : 0 < τ) (L : Set (Set Space)) (cl : L.Countable)
    (pl : ∀ P ∈ L, ∃ (H : Space →L[ℝ] ℝ) (d : ℝ), P = {x | H x = d}) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ, (∀ k, vertices K w x k ∈ through K (wz K hw hs x)) →
        ∀ P ∈ L, ∀ i j : Fin 4, vertices K w x i ≠ vertices K w x j →
          vertices K w x i ∈ K.activeImage P → vertices K w x j ∈ K.activeImage P →
          key K hw hs x ∈ ⋃₀ E := by
  letI : Countable L := cl.to_subtype
  let I := ℕ × (Bool → ℤ) × L × Fin 4 × Fin 4
  let S (u : I) := qWindow (τ := τ) K hw hs u.2.1 ∩
    {x | mark K hw hs x = 0} ∩
    {x | 1/((u.1:ℝ)+1) ≤ dist (vertices K w x u.2.2.2.1) (vertices K w x u.2.2.2.2)} ∩
    {x | vertices K w x u.2.2.2.1 ∈ K.activeImage u.2.2.1.val ∧
         vertices K w x u.2.2.2.2 ∈ K.activeImage u.2.2.1.val}
  let D (u : I) := key K hw hs '' S u
  refine ⟨range D,countable_range D,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    have cv (k) : Continuous (fun x : FrameBase τ => vertices K w x k) :=
      (continuous_apply k).comp (vertices_continuous K w)
    have act (k) : IsClosed {x : FrameBase τ | vertices K w x k ∈ K.activeImage u.2.2.1.val} :=
      (K.activeImage_compact _).isClosed.preimage (cv k)
    have cs : IsCompact (S u) := ((((qWindow_closed K hw hs u.2.1).inter
      (isClosed_eq (mark_cont K hw hs) continuous_const)).inter
      (isClosed_le continuous_const ((cv u.2.2.2.1).dist (cv u.2.2.2.2)))).inter
      ((act u.2.2.2.1).inter (act u.2.2.2.2))).isCompact
    refine ⟨cs.image (key_cont K hw hs),two_active_small K hw hs ht cs (n := u.2.1)
      (fun _ h => h.1.1.1) (fun x h => (mark_zero K hw hs x).mp h.1.1.2)
      (pl _ u.2.2.1.property) (i := u.2.2.2.1) (j := u.2.2.2.2) ?_
      (fun _ h => h.2.1) (fun _ h => h.2.2)⟩
    intro x hx
    exact dist_pos.mp (lt_of_lt_of_le (show 0 < 1/((u.1:ℝ)+1) by positivity) hx.1.2)
  intro x on P hp i j ij hi hj
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (dist_pos.mpr ij)
  obtain ⟨n,hn⟩ := qWindow_cover K hw hs x
  let u : I := (m,n,⟨P,hp⟩,i,j)
  exact mem_sUnion.mpr ⟨D u,mem_range_self _,x,
    ⟨⟨⟨hn,(mark_zero K hw hs x).mpr on⟩,hm.le⟩,hi,hj⟩,rfl⟩

theorem two_active_distinct_cover (ht : 0 < τ) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ, (∀ k, vertices K w x k ∈ through K (wz K hw hs x)) →
        ∀ P ∈ Support.planes K, ∀ i j : Fin 4, vertices K w x i ≠ vertices K w x j →
          vertices K w x i ∈ K.activeImage P → vertices K w x j ∈ K.activeImage P →
          key K hw hs x ∈ ⋃₀ E := by
  apply two_active_planes_cover K hw hs ht _ (Support.countable_planes K)
  rintro _ ⟨H,d,_,_,rfl,_⟩
  exact ⟨H,d,rfl⟩

end
end Tame.Ray.Box.Rear
