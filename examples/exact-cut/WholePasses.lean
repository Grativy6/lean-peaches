import ThreeMenus

/-! If one of the four-address menus works, repeat the whole menu to
correct damaged replies. This says nothing about every optimal long list. -/
namespace ExactCut
open Finset Seven MissingReply

def copiesOf (q : Finset ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (q.sort (· ≤ ·)) ++ copiesOf q n

theorem length_copies (q : Finset ℕ) (g : ℕ) :
    (copiesOf q g).length = q.card*g := by
  induction g with
  | zero => simp [copiesOf]
  | succ g ih => simp [copiesOf,ih,Nat.mul_succ,add_comm]

theorem corrected {m d : ℕ} {q : Finset ℕ} (ok : separates m d q) (e f : ℕ) :
    solves m d (copiesOf q (gap e f)) e f := by
  apply (target_iff (@truth m d) label (copiesOf q (gap e f)) e f).mpr
  intro s t ne
  have diff : ∃ x ∈ q, truth s x ≠ truth t x := by
    by_contra! no
    exact ne (ok _ _ _ _ s.property t.property fun x hx => by
      simpa [truth,answer] using no x hx)
  obtain ⟨x,hx,bad⟩ := diff
  have one : 0 < ((q.sort (· ≤ ·)).filter (fun x => truth s x != truth t x)).length := by
    rw [List.length_pos_iff]
    intro h
    have mem : x ∈ (q.sort (· ≤ ·)).filter (fun x => truth s x != truth t x) :=
      List.mem_filter.mpr ⟨by simpa using hx,bne_iff_ne.mpr bad⟩
    simp [h] at mem
  generalize gap e f = n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [copiesOf,List.filter_append,List.length_append]
    omega

theorem only_if {m d : ℕ} {q : Finset ℕ} (e f g : ℕ)
    (ok : solves m d (copiesOf q g) e f) : separates m d q := by
  intro i j r t hr ht matchQ
  by_contra ne
  have h := (target_iff (@truth m d) label _ _ _).mp ok ⟨(i,r),hr⟩ ⟨(j,t),ht⟩ ne
  change gap e f ≤ ((copiesOf q g).filter fun x => answer r x != answer t x).length at h
  have none (n : ℕ) : ((copiesOf q n).filter fun x => answer r x != answer t x) = [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [copiesOf,List.filter_append,ih,List.append_nil,List.filter_eq_nil_iff]
      intro x hx
      have eq := matchQ x (by simpa using hx)
      simp [answer,eq]
  simp [none,gap] at h

theorem trio (q : Finset ℕ) (short : q.card ≤ 4) :
    solves 16 17 (copiesOf q 3) 0 1 ↔
      q = {1,16,49,64} ∨ q = {1,16,49,33} ∨ q = {64,49,16,32} := by
  rw [← six q short]
  exact ⟨only_if 0 1 3,fun ok => corrected ok 0 1⟩

theorem brittle {d : ℕ} (pos : 1 ≤ d) (fits : d ≤ 64) (e f g : ℕ)
    (ok : solves 16 d (copiesOf {1,16,49,33} g) e f) : d = 17 := by
  have h := (sixteen pos fits 33).mp (only_if e f g ok)
  omega
end ExactCut
