module

public import LateFields

@[expose] public section

/-! Compact projected targets on a single test. The inequalities for the
two colors include a fixed positive station margin, so no strict-order
boundary needs to be discarded when taking a limit of records. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)
    {m n k : ℕ} (E : PlaneEquation A.P) (rev : Bool)

def hitPoint (rev : Bool) (z : (A.test m n k).S) : Space :=
  K.curve (A.clock6 z (if rev then 5 else 2))

def allHits (rev : Bool) (m n k : ℕ) : Set Space :=
  (A.hitPoint (m := m) (n := n) (k := k) rev) ''
    {z | (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))}

def target (u : ℝ) (m n k : ℕ) : Set Space :=
  (A.hitPoint (m := m) (n := n) (k := k) rev) ''
    {z | A.mark z rev + (A.R 0).σ ≤ A.mark z (!rev) ∧
      ∃ i j, firstLabel rev i j = 0 ∧ A.Signed E (if rev then 1 else u) (if rev then u else 1) i j z}

theorem hitPoint_cont (m n k : ℕ) :
    Continuous (A.hitPoint (m := m) (n := n) (k := k) rev) :=
  K.continuous.comp ((continuous_apply _).comp
    ((timesOf_cont (A.test m n k).hw (A.test m n k).hs).comp continuous_subtype_val))

theorem hits_compact (m n k : ℕ) : IsCompact (A.allHits rev m n k) := by
  letI := isCompact_iff_compactSpace.mp (A.test m n k).compact
  exact (isClosed_connectedComponent.preimage (A.test m n k).base_cont).isCompact.image
    (A.hitPoint_cont rev m n k)

theorem hits_on {x : Space} (hx : x ∈ A.allHits rev m n k) (G : PlaneEquation A.P) :
    x ∈ range K.curve ∩ A.P := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨mem_range_self _,((A.pin.universal _ G).1 z hz).1 _⟩

theorem closed_signed (m n k : ℕ) (a b : ℝ) (i j : Fin 6) :
    IsClosed {z : (A.test m n k).S | A.Signed E a b i j z} := by
  let D := A.test m n k
  have side (l : Fin 6) (s : ℝ) : IsClosed {z : D.S | D.side E.H E.d z.val l s} :=
    isClosed_closure.preimage ((D.time_cont l).comp continuous_subtype_val)
  exact (isClosed_connectedComponent.preimage D.base_cont).inter
    ((isClosed_const).inter ((side i (a * Model.orient i)).inter (side j (b * Model.orient j))))

theorem target_compact (u : ℝ) (m n k : ℕ) : IsCompact (A.target E rev u m n k) := by
  let D := A.test m n k
  letI := isCompact_iff_compactSpace.mp D.compact
  have cm (r : Bool) : Continuous (fun z : D.S => A.mark z r) :=
    (D.value_cont r).comp continuous_subtype_val
  have cg := isClosed_le ((cm rev).add (continuous_const (y := (A.R 0).σ))) (cm (!rev))
  apply IsCompact.image _ (A.hitPoint_cont rev m n k)
  apply IsClosed.isCompact
  simp only [setOf_and,setOf_exists]
  exact cg.inter (isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun j => isClosed_const.inter (A.closed_signed E m n k _ _ i j))

theorem target_sub (u : ℝ) (m n k : ℕ) : A.target E rev u m n k ⊆ A.allHits rev m n k := by
  rintro _ ⟨z,⟨_,i,j,_,s⟩,rfl⟩
  exact ⟨z,s.1,rfl⟩

variable {A E rev}
theorem LateRecord.target_mem {u : ℝ} {i j : Fin 6} {z : (A.test m n k).S}
    (s : A.LateRecord E rev u i j z) :
    A.hitPoint rev z ∈ A.target E rev u m n k :=
  ⟨z,⟨s.2.1,i,j,s.2.2.1,s.1⟩,rfl⟩

def Accurate (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool) (m n k : ℕ) : Prop :=
  ∀ u : ℝ, u = 1 ∨ u = -1 → ∀ x ∈ A.target E rev u m n k,
    ∃ (z : (A.test m n k).S) (i j : Fin 6), A.hitPoint rev z = x ∧ A.LateRecord E rev u i j z

theorem accurate (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (ready : A.Ready m) (n : ℕ) : ∀ᶠ k in atTop, A.Accurate E rev m n k := by
  filter_upwards [mix.axis_records no ready n,mix.opposite_records no ready n] with k ax op
  rintro u hu x ⟨z,⟨gap,i,j,zero,s⟩,rfl⟩
  refine ⟨z,i,j,rfl,?_⟩
  rcases hu with rfl|rfl
  · have earlier := (lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap
    have signed : A.Signed E (if rev ∧ j ≠ 5 then -1 else 1)
        (if ¬rev ∧ i ≠ 0 then -1 else 1) i j z := by
      have mir : ∀ l, mirrorLabel l = 0 ↔ l = 5 := by decide
      cases rev <;> simp [firstLabel,mir] at zero <;> simpa [zero] using s
    exact (ax rev i j z signed earlier).2
  apply op
  cases rev <;> simpa using s

end
end Tame.Ray.Box.ScaleArray
