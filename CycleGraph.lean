module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Function.Iterate

/-!
# Ordering a finite family of edges with degree two

An oriented edge has two involutions. Reversal changes the chosen
endpoint of the edge. Switching chooses the other edge at that endpoint.
Walking consists of one reversal and one switch. If a walk reached a
reversed copy of one of its own edges, reflection in the middle of the
walk would give a fixed point of one of the involutions. Thus either
direction of traversal orders a component without repeated edges.
-/

@[expose] public section
namespace WeakSakuma
open Set Function
open scoped Classical
noncomputable section

namespace CycleWalk
variable {J E : Type}

abbrev Dart (J : Type) := J × Bool

def rev (d : Dart J) : Dart J := (d.1,!d.2)
def start (a b : J → E) (d : Dart J) := if d.2 then b d.1 else a d.1

theorem rev_rev (d : Dart J) : rev (rev d) = d := by
  rcases d with ⟨i,_|_⟩ <;> rfl

theorem rev_ne (d : Dart J) : rev d ≠ d := by
  rcases d with ⟨i,_|_⟩ <;> simp [rev]

theorem rev_cases {d e : Dart J} (h : d.1 = e.1) : d = e ∨ d = rev e := by
  rcases d with ⟨i,di⟩
  rcases e with ⟨j,dj⟩
  change i = j at h
  subst i
  cases di <;> cases dj <;> simp [rev]

structure Switch (a b : J → E) where
  sw : Dart J → Dart J
  same : ∀ d, start a b (sw d) = start a b d
  ne : ∀ d, sw d ≠ d
  only : ∀ d e, start a b e = start a b d → e = d ∨ e = sw d

theorem make_switch (a b : J → E) (ne : ∀ j, a j ≠ b j)
    (degree : ∀ x : E, (∃ j, x = a j ∨ x = b j) →
      ∃ j k, j ≠ k ∧ ∀ i, (x = a i ∨ x = b i) ↔ i = j ∨ i = k) :
    Nonempty (Switch a b) := by
  have endpoint (d : Dart J) : start a b d = a d.1 ∨ start a b d = b d.1 := by
    rcases d with ⟨i,_|_⟩ <;> simp [start]
  have uniq {d e : Dart J} (ed : d.1 = e.1) (h : start a b d = start a b e) : d = e := by
    rcases rev_cases ed with yes|rfl
    · exact yes
    rcases e with ⟨i,_|_⟩
    · exact (ne i h.symm).elim
    · exact (ne i h).elim
  have other (d : Dart J) : ∃ u : Dart J, start a b u = start a b d ∧ u ≠ d ∧
      ∀ e, start a b e = start a b d → e = d ∨ e = u := by
    obtain ⟨i,j,n,inc⟩ := degree (start a b d) ⟨_,endpoint d⟩
    obtain ⟨k,diff,two⟩ : ∃ k, d.1 ≠ k ∧ ∀ l,
        (start a b d = a l ∨ start a b d = b l) ↔ l = d.1 ∨ l = k := by
      rcases (inc d.1).mp (endpoint d) with e|e
      · exact ⟨j,e.symm ▸ n,by rw [e]; exact inc⟩
      · exact ⟨i,e.symm ▸ n.symm,fun l => by rw [e,inc,or_comm]⟩
    obtain ⟨u,uk,hu⟩ : ∃ u : Dart J, u.1 = k ∧ start a b u = start a b d := by
      rcases (two k).mpr (Or.inr rfl) with e|e
      · exact ⟨(k,false),rfl,e.symm⟩
      · exact ⟨(k,true),rfl,e.symm⟩
    refine ⟨u,hu,fun e => diff ((congrArg Prod.fst e).symm.trans uk),?_⟩
    intro e he
    rcases (two e.1).mp (he ▸ endpoint e) with p|p
    · exact Or.inl (uniq p he)
    · exact Or.inr (uniq (p.trans uk.symm) (he.trans hu.symm))
  choose sw same diff only using other
  exact ⟨⟨sw,same,diff,only⟩⟩

namespace Switch
variable {a b : J → E} (C : Switch a b)

theorem invol : Involutive C.sw := fun d =>
  (C.only d (C.sw (C.sw d)) ((C.same _).trans (C.same _))).resolve_right (C.ne _)

def step (d : Dart J) := C.sw (rev d)
theorem injective : Injective C.step :=
  C.invol.injective.comp (show Involutive (rev (J := J)) from rev_rev).injective

theorem reflect (d : Dart J) : C.step (rev (C.step d)) = rev d := by
  rw [step,rev_rev]
  exact C.invol _

theorem never (n : ℕ) (d : Dart J) : C.step^[n] d ≠ rev d := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    match n with
    | 0 => exact (rev_ne d).symm
    | 1 => exact C.ne (rev d)
    | k+2 =>
      intro bad
      rw [iterate_succ_apply',iterate_succ_apply] at bad
      exact ih k (by omega) (C.step d) (C.injective (bad.trans (C.reflect d).symm))

theorem not_back (m n : ℕ) (d : Dart J) : C.step^[m] d ≠ rev (C.step^[n] d) := by
  rcases le_total n m with nm|mn
  · rw [← Nat.sub_add_cancel nm,iterate_add_apply]
    exact C.never _ _
  · intro bad
    have bad' := (congrArg rev bad).symm
    rw [rev_rev,← Nat.sub_add_cancel mn,iterate_add_apply] at bad'
    exact C.never _ _ bad'

theorem reverse_walk (n : ℕ) (d : Dart J) :
    C.step^[n] (rev (C.step^[n] d)) = rev d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply,ih,C.reflect]

variable [Fintype J]

theorem returns (d : Dart J) : ∃ n : ℕ, 0 < n ∧ C.step^[n] d = d := by
  by_contra no
  have lt (m n : ℕ) (h : m < n) (eq : C.step^[m] d = C.step^[n] d) : False := by
    refine no ⟨n-m,by omega,C.injective.iterate m ?_⟩
    rw [← iterate_add_apply, Nat.add_sub_of_le h.le]
    exact eq.symm
  apply not_injective_infinite_finite (fun n : ℕ => C.step^[n] d)
  intro m n eq
  rcases lt_trichotomy m n with h|h|h
  · exact (lt m n h eq).elim
  · exact h
  · exact (lt n m h eq.symm).elim

def length (d : Dart J) := Nat.find (C.returns d)
theorem pos (d : Dart J) : 0 < C.length d := (Nat.find_spec (C.returns d)).1
theorem period (d : Dart J) : C.step^[C.length d] d = d := (Nat.find_spec (C.returns d)).2
instance length_ne (d : Dart J) : NeZero (C.length d) := ⟨(C.pos d).ne'⟩

def atIndex (d : Dart J) (i : Fin (C.length d)) := C.step^[i.val] d

theorem atIndex_inj (d : Dart J) : Injective (C.atIndex d) := by
  have lt (i j : Fin (C.length d)) (h : i.val < j.val)
      (he : C.atIndex d i = C.atIndex d j) : False := by
    have smaller : C.length d ≤ j.val - i.val := by
      refine Nat.find_min' (C.returns d) ⟨by omega, C.injective.iterate i.val ?_⟩
      rw [← iterate_add_apply,Nat.add_sub_of_le h.le]
      exact he.symm
    omega
  intro i j eq
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (lt i j h eq).elim
  · exact Fin.ext h
  · exact (lt j i h eq.symm).elim

theorem atIndex_succ (d : Dart J) (i : Fin (C.length d)) :
    C.atIndex d (i+1) = C.step (C.atIndex d i) := by
  change C.step^[(i+1).val] d = C.step (C.step^[i.val] d)
  rw [← iterate_succ_apply' C.step,Nat.succ_eq_add_one]
  have modEq : (i+1).val = (i.val+1) % C.length d := by
    change (i.val + (1 % C.length d)) % C.length d = _
    exact Nat.add_mod_mod _ _ _
  rw [modEq]
  by_cases h : i.val+1 < C.length d
  · rw [Nat.mod_eq_of_lt h]
  · have hi : i.val+1 = C.length d := by omega
    rw [hi,Nat.mod_self,C.period]
    rfl

theorem indexed (d : Dart J) (n : ℕ) : ∃ i : Fin (C.length d), C.atIndex d i = C.step^[n] d := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨i,e⟩ := ih
    exact ⟨i+1,by rw [C.atIndex_succ,e,iterate_succ_apply']⟩

theorem edges_inj (d : Dart J) : Injective (fun i => (C.atIndex d i).1) := by
  intro i j h
  exact C.atIndex_inj d ((rev_cases h).resolve_right (C.not_back i.val j.val d))

theorem prev (d : Dart J) (n : ℕ) :
    ∃ k, C.step (C.step^[k] d) = C.step^[n] d := by
  refine ⟨n + C.length d - 1,?_⟩
  have pos := C.pos d
  rw [← iterate_succ_apply' C.step,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ n + C.length d),
    iterate_add_apply,C.period]

theorem vertices_inj (d : Dart J) : Injective (fun i => start a b (C.atIndex d i)) := by
  intro i j h
  rcases C.only _ _ h with eq|eq
  · exact C.atIndex_inj d eq
  obtain ⟨k,hk⟩ := C.prev d j.val
  have eq' : C.step^[i.val] d = rev (C.step^[k] d) :=
    eq.trans ((congrArg C.sw hk.symm).trans (C.invol _))
  exact (C.not_back i.val k d eq').elim

omit [Fintype J] in
def edges (d : Dart J) : Set J := range fun n : ℕ => (C.step^[n] d).1

omit [Fintype J] in
theorem own_edge (d : Dart J) : d.1 ∈ C.edges d := ⟨0,rfl⟩

theorem next_mem {d e : Dart J} (h : e.1 ∈ C.edges d) : (C.step e).1 ∈ C.edges d := by
  obtain ⟨n,hn⟩ := h
  rcases rev_cases hn.symm with rfl|rfl
  · exact ⟨n+1,by dsimp only; rw [iterate_succ_apply']⟩
  · obtain ⟨k,hk⟩ := C.prev d n
    exact ⟨k,by rw [← hk,C.reflect]; rfl⟩

theorem subset {d e : Dart J} (h : e.1 ∈ C.edges d) : C.edges e ⊆ C.edges d := by
  rintro _ ⟨n,rfl⟩
  induction n with
  | zero => exact h
  | succ n ih =>
    dsimp only
    rw [iterate_succ_apply']
    exact C.next_mem ih

theorem equal {d e : Dart J} (h : e.1 ∈ C.edges d) : C.edges e = C.edges d := by
  refine Set.Subset.antisymm (C.subset h) (C.subset ?_)
  obtain ⟨n,hn⟩ := h
  have mem : (rev (C.step^[n] d)).1 ∈ C.edges e := by
    change (C.step^[n] d).1 ∈ C.edges e
    dsimp only at hn
    rw [hn]
    exact C.own_edge e
  apply C.subset mem
  exact ⟨n,by dsimp only; rw [C.reverse_walk]; rfl⟩

theorem match_edge {d e : Dart J} (h : start a b d = start a b e) :
    C.edges d = C.edges e := by
  rcases C.only _ _ h with rfl|eq
  · rfl
  apply C.equal
  have hr : (rev e).1 ∈ C.edges e := C.own_edge e
  have hs : C.step (rev e) = C.sw e := by rw [step,rev_rev]
  rw [eq,← hs]
  exact C.next_mem hr

theorem meet {d e : Dart J} (i : Fin (C.length d)) (j : Fin (C.length e))
    (h : start a b (C.atIndex d i) = start a b (C.atIndex e j)) :
    C.edges d = C.edges e := by
  have li : C.edges (C.atIndex d i) = C.edges d := C.equal ⟨i.val,rfl⟩
  have rj : C.edges (C.atIndex e j) = C.edges e := C.equal ⟨j.val,rfl⟩
  exact li.symm.trans ((C.match_edge h).trans rj)

theorem adjacent (d : Dart J) (i : Fin (C.length d)) :
    (a (C.atIndex d i).1 = start a b (C.atIndex d i) ∧
      b (C.atIndex d i).1 = start a b (C.atIndex d (i+1))) ∨
    (b (C.atIndex d i).1 = start a b (C.atIndex d i) ∧
      a (C.atIndex d i).1 = start a b (C.atIndex d (i+1))) := by
  rw [C.atIndex_succ,step,C.same]
  rcases C.atIndex d i with ⟨k,_|_⟩ <;> simp [start,rev]

end Switch
end CycleWalk

open CycleWalk in
theorem cycle_graph {J E : Type} [Fintype J] (a b : J → E) (ne : ∀ j, a j ≠ b j)
    (degree : ∀ x : E, (∃ j, x = a j ∨ x = b j) →
      ∃ j k, j ≠ k ∧ ∀ i, (x = a i ∨ x = b i) ↔ i = j ∨ i = k) :
    ∃ (L : Type) (_ : Fintype L) (n : L → ℕ) (nz : ∀ l, NeZero (n l))
      (e : ∀ l, Fin (n l) → J) (s : ∀ l, Fin (n l) → E),
      (∀ l, Injective (s l)) ∧
      (∀ l m, l ≠ m → Disjoint (range (s l)) (range (s m))) ∧
      (∀ j, ∃ l i, e l i = j) ∧ (∀ l, Injective (e l)) ∧
      ∀ l, letI := nz l
           ∀ i, (a (e l i) = s l i ∧ b (e l i) = s l (i+1)) ∨
                (b (e l i) = s l i ∧ a (e l i) = s l (i+1)) := by
  obtain ⟨C⟩ := make_switch a b ne degree
  let L := ↥(range C.edges)
  let d (l : L) := l.property.choose
  have hd (l : L) : C.edges (d l) = l.val := l.property.choose_spec
  have inj : Injective d := fun {l m} h =>
    Subtype.ext ((hd l).symm.trans ((congrArg C.edges h).trans (hd m)))
  refine ⟨L,Fintype.ofInjective d inj,fun l => C.length (d l),fun l => C.length_ne (d l),
    fun l i => (C.atIndex (d l) i).1,fun l i => start a b (C.atIndex (d l) i),
    fun l => C.vertices_inj (d l),?_,?_,fun l => C.edges_inj (d l),fun l => C.adjacent (d l)⟩
  · intro l m ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    have eq := C.meet j i h
    exact ne (Subtype.ext ((hd l).symm.trans (eq.symm.trans (hd m))))
  · intro j
    let l : L := ⟨C.edges (j,false),⟨(j,false),rfl⟩⟩
    have h : j ∈ C.edges (d l) := by rw [hd]; exact C.own_edge (j,false)
    obtain ⟨n,hn⟩ := h
    obtain ⟨i,hi⟩ := C.indexed (d l) n
    exact ⟨l,i,(congrArg Prod.fst hi).trans hn⟩

end
end WeakSakuma
end
