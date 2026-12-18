module

public import SignedWindingOne
public import Tame.BoxSeparator

@[expose] public section

/-! The integer seam calculation for two actual auxiliary variables.
The first coordinate is circle time, the next is the rescaled arc gap;
the final two are the independent gap parameters. -/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
namespace IntegralGrid
abbrev Cube := Dir Bool → Time
abbrev Row := Option Bool
def vertex (t : ℕ → Time) (p : Signed.Pt) : Cube
  | none => t p.1
  | some none => t p.2.1
  | some (some false) => t p.2.2.1
  | some (some true) => t p.2.2.2

def bit (x : ℝ) : ℤ := if x < 0 then 0 else 1

def sample (h : Row → Sq Bool → ℝ) (t : ℕ → Time) (i : Row) (p : Signed.Pt) : ℤ :=
  bit (h i (pack (vertex t p)))

lemma fine (U : Set Cube) (op : IsOpen U) (h : Row → Sq Bool → ℝ)
    (ch : ∀ i, Continuous (h i))
    (free : ∀ x : Cube, (∀ i, h i (pack x) = 0) → x ∈ U) :
    ∃ (n : ℕ) (t : ℕ → Time), t 0 = 0 ∧ t n = 1 ∧
    ∀ p, (∃ i, Signed.Flat (sample h t i) p) ∨
      ∀ q, Signed.Cell p q → JoinedIn U (vertex t p) (vertex t q) := by
  classical
  have nb (x : Cube) : ∃ V : Set Cube, IsOpen V ∧ x ∈ V ∧
      ((∃ i, ∀ y ∈ V, bit (h i (pack y)) = bit (h i (pack x))) ∨
       ∀ y ∈ V, JoinedIn U x y) := by
    by_cases zero : ∀ i, h i (pack x) = 0
    · obtain ⟨V,sub,o,mem⟩ := mem_nhds_iff.mp (Grid.local_join op (free x zero))
      exact ⟨V,o,mem,Or.inr (fun _ hy => sub hy)⟩
    push Not at zero
    obtain ⟨i,ne⟩ := zero
    have c := (ch i).comp (pack_cont (ι := Bool))
    rcases ne.lt_or_gt with neg|pos
    · exact ⟨{y | h i (pack y) < 0},isOpen_lt c continuous_const,neg,
        Or.inl ⟨i,fun y hy => (if_pos hy).trans (if_pos neg).symm⟩⟩
    · exact ⟨{y | 0 < h i (pack y)},isOpen_lt continuous_const c,pos,
        Or.inl ⟨i,fun y hy => (if_neg (not_lt.mpr (le_of_lt hy))).trans
          (if_neg (not_lt.mpr pos.le)).symm⟩⟩
  choose V o vmem good using nb
  obtain ⟨δ,pos,ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ o
    (fun x _ => mem_iUnion.mpr ⟨x,vmem x⟩)
  have le : (0:ℝ) ≤ 1 := zero_le_one
  have step := half_pos pos
  let t := Icc.addNSMul le (δ / 2)
  have mono : Monotone t := Icc.monotone_addNSMul le step.le
  obtain ⟨N,stop⟩ := Icc.addNSMul_eq_right le step
  refine ⟨N,t,Subtype.ext (Icc.addNSMul_zero le),Subtype.ext (stop N le_rfl),?_⟩
  intro p
  obtain ⟨x,sub⟩ := ball (vertex t p) trivial
  have here : vertex t p ∈ V x := sub (Metric.mem_ball_self pos)
  have near (q) (e : Signed.Cell p q) : vertex t q ∈ V x := by
    apply sub
    apply Metric.mem_ball.mpr
    apply (dist_pi_lt_iff pos).mpr
    have aux (a b : ℕ) (h : a ≤ b ∧ b ≤ a+1) : dist (t b) (t a) < δ :=
      (Icc.abs_sub_addNSMul_le le step.le a ⟨mono h.1,mono h.2⟩).trans_lt (half_lt_self pos)
    rintro (_|(_|(_|_)))
    · exact aux _ _ e.1
    · exact aux _ _ e.2.1
    · exact aux _ _ e.2.2.1
    · exact aux _ _ e.2.2.2
  rcases good x with ⟨i,eq⟩|joins
  · exact Or.inl ⟨i,fun q e => (eq _ (near q e)).trans (eq _ here).symm⟩
  · exact Or.inr fun q e => (joins _ here).symm.trans (joins _ (near q e))

def placed (t : ℕ → Time) (p : Signed.Pt) (k : ℤ) : Strip Bool :=
  shift k (lift (pack (vertex t p)))

theorem signed_paths {A B : Set (Sq Bool)} (ha : IsClosed A) (hb : IsClosed B)
    (sa : Seam A) (sb : Seam B)
    (h : Row → Sq Bool → ℝ) (ch : ∀ i, Continuous (h i))
    (seam : ∀ i y, h i (0,y) = h i (1,y))
    (walls : ∀ i (x : Cube),
      (x (some i) = 0 → h i (pack x) < 0) ∧ (x (some i) = 1 → 0 < h i (pack x)))
    (free : ∀ p, (∀ i, h i p = 0) → p ∉ A ∪ B) :
    Winding.Total (fun n => ∃ p : Strip Bool,
      JoinedIn {q : Strip Bool | (wrap q.1,q.2) ∉ A ∪ B} p (shift n p)) 1 := by
  let U := pack ⁻¹' (A ∪ B)ᶜ
  let V := {q : Strip Bool | (wrap q.1,q.2) ∉ A ∪ B}
  obtain ⟨N,t,t0,tN,near⟩ := fine U ((ha.union hb).isOpen_compl.preimage pack_cont)
    h ch (fun x => free (pack x))
  have low (i : Row) (p : Signed.Pt) (eq : vertex t p (some i) = 0) :
      sample h t i p = 0 := if_pos ((walls i _).1 eq)
  have high (i : Row) (p : Signed.Pt) (eq : vertex t p (some i) = 1) :
      sample h t i p = 1 := if_neg (not_lt.mpr ((walls i _).2 eq).le)
  have per (i : Row) (y z w : ℕ) :
      sample h t i (N,y,z,w) = sample h t i (0,y,z,w) := by
    let face : Face Bool := (t y, fun b => if b then t w else t z)
    have eq (a : ℕ) : pack (vertex t (a,y,z,w)) = (t a,face) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext b
      cases b <;> rfl
    unfold sample
    rw [eq,eq,tN,t0,seam]
  let C : Signed.Coloring := {
    n := N
    b := sample h t none
    c := sample h t (some false)
    e := sample h t (some true)
    walls := ⟨fun _ _ _ => ⟨low _ _ t0, high _ _ tN⟩,
      fun _ _ _ => ⟨low _ _ t0, high _ _ tN⟩,fun _ _ _ => ⟨low _ _ t0, high _ _ tN⟩⟩
    periodic := fun y z w => ⟨per _ y z w, per _ y z w, per _ y z w⟩ }
  have joins (p q : Signed.Pt) (k : ℤ) (live : C.active p) (cell : Signed.Cell p q) :
      JoinedIn V (placed t p k) (placed t q k) := by
    have j : JoinedIn U (vertex t p) (vertex t q) := by
      rcases near p with ⟨i,flat⟩|all
      · exfalso
        apply live.2
        rcases i with _|(_|_)
        · exact Or.inl flat
        · exact Or.inr (Or.inl flat)
        · exact Or.inr (Or.inr flat)
      exact all q cell
    have c : Continuous (fun x : Cube => shift k (lift (pack x))) :=
      (((pack_cont (ι := Bool)).fst.subtype_val.add continuous_const).prodMk pack_cont.snd)
    refine (j.map c.continuousOn).mono ?_
    rintro _ ⟨x,hx,rfl⟩
    have m := up sa sb (pack x) hx
    simpa only [V,Set.mem_setOf_eq,shift,wrap_add] using m
  let R : Signed.Coloring.Realization C (Strip Bool) (JoinedIn V) := {
    point := placed t
    free := by
      intro p m ne eq
      have a := congrArg Prod.fst eq
      simp [placed,shift] at a
      exact ne a
    seam := by
      intro y z w k _
      change placed t (N,y,z,w) k = placed t (0,y,z,w) (k+1)
      apply Prod.ext
      · simp [placed,shift,lift,pack,vertex,tN,t0,add_comm]
      · refine Prod.ext rfl ?_
        funext b
        cases b <;> rfl
    localJoin := joins
    symm := JoinedIn.symm
    trans := JoinedIn.trans }
  apply R.total_of_joined
  intro p n _ j
  exact ⟨_,by simpa only [R,placed,shift_zero] using j⟩

theorem signed_separator {A B : Set (Sq Bool)} (ha : IsClosed A) (hb : IsClosed B)
    (sa : Seam A) (sb : Seam B)
    (low : ∀ x u, (x,0,u) ∈ A) (high : ∀ x u, (x,1,u) ∈ B)
    (f : Bool → Sq Bool → ℝ) (cf : ∀ i, Continuous (f i))
    (ef : ∀ i y, f i (0,y) = f i (1,y))
    (neg : ∀ i p, p.2.2 i = 0 → f i p < 0)
    (pos : ∀ i p, p.2.2 i = 1 → 0 < f i p)
    (dis : ∀ p ∈ A ∩ B, ¬ ∀ i, f i p = 0) :
    Winding.Total (fun n => ∃ p : Strip Bool,
      JoinedIn {q : Strip Bool | (wrap q.1,q.2) ∉ A ∪ B} p (shift n p)) 1 := by
  let Z := {p | ∀ i, f i p = 0}
  have cz : IsClosed Z := by
    rw [show Z = ⋂ i, {p | f i p = 0} by ext; simp [Z]]
    exact isClosed_iInter fun i => isClosed_eq (cf i) continuous_const
  have sz : Seam Z := fun y => forall_congr' fun i => by rw [ef i y]
  let L := (A ∩ Z) ∪ {p : Sq Bool | p.2.1 = 0}
  let R := (B ∩ Z) ∪ {p : Sq Bool | p.2.1 = 1}
  have cl : IsClosed L := (ha.inter cz).union (isClosed_eq continuous_snd.fst continuous_const)
  have cr : IsClosed R := (hb.inter cz).union (isClosed_eq continuous_snd.fst continuous_const)
  have sl : Seam L := fun y => or_congr (and_congr (sa y) (sz y)) Iff.rfl
  have sr : Seam R := fun y => or_congr (and_congr (sb y) (sz y)) Iff.rfl
  have sep : Disjoint L R := by
    apply disjoint_left.mpr
    rintro ⟨x,y,u⟩ (⟨a,z⟩|lo) (⟨b,zz⟩|hi)
    · exact dis _ ⟨a,b⟩ z
    · change y = 1 at hi
      subst y
      exact dis _ ⟨a,high x u⟩ z
    · change y = 0 at lo
      subst y
      exact dis _ ⟨low x u,b⟩ zz
    · exact zero_ne_one ((show y = 0 from lo).symm.trans hi)
  obtain ⟨d,cd,ed,dl,dr⟩ := coloring cl cr sl sr sep
  let h : Option Bool → Sq Bool → ℝ := fun j => Option.elim j d f
  apply signed_paths ha hb sa sb h
  · rintro (_|i)
    · exact cd
    exact cf i
  · rintro (_|i)
    · exact ed
    exact ef i
  · rintro (_|i) x
    · exact ⟨fun e => dl _ (Or.inr e),fun e => dr _ (Or.inr e)⟩
    exact ⟨neg i (pack x),pos i (pack x)⟩
  · intro p all
    have z : p ∈ Z := fun i => all (some i)
    have e : d p = 0 := all none
    rintro (a|b)
    · exact (dl p (Or.inl ⟨a,z⟩)).ne e
    · exact (dr p (Or.inl ⟨b,z⟩)).ne e.symm

end IntegralGrid
end
end Tame.Ray.Box
