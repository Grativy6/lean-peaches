import TotalCopies

namespace Ticket
open Finset

abbrev Row := ℕ → ℕ
abbrev Table := ℕ → Row
def bill (n : ℕ) (p : Row) := ∑ i ∈ range n, p i
def load (a : Table) (t j : ℕ) := bill t fun i => a i j

def price (n u k : ℕ) (p : Row) : Prop :=
  (∀ i < n, p i ≤ u) ∧ bill n p ≤ k*u
def serves (n u k : ℕ) (p : Row) (a : Table) : Prop :=
  (∀ i < n, ∀ j < u, a i j ≤ 1) ∧
  (∀ i < n, bill u (a i)=p i) ∧ (∀ j < u, load a n j ≤ k)
def evenAt (n u : ℕ) (p : Row) (a : Table) : Prop :=
  ∀ t ≤ n, ∀ j < u,
    u * load a t j < bill t p+u ∧ bill t p < u * load a t j+u

def tickets (u : ℕ) (p : Row) (i j : ℕ) :=
  (bill (i+1) p + j) / u - (bill i p + j) / u

variable {n u k t i j : ℕ} {a b : Table} {p : Row}

theorem bill_next (i : ℕ) (p : Row) :
    bill (i+1) p = bill i p + p i := sum_range_succ p i

theorem lower (h : serves n u k p a) : price n u k p := by
  obtain ⟨binary,rows,cols⟩ := h
  constructor
  · intro i hi
    rw [← rows i hi]
    calc
      _ ≤ ∑ _j ∈ range u, (1:ℕ) := sum_le_sum fun j hj => binary i hi j (mem_range.mp hj)
      _ = u := by simp
  · unfold bill
    calc
      _ = ∑ i ∈ range n, ∑ j ∈ range u, a i j :=
            sum_congr rfl fun i hi => (rows i (mem_range.mp hi)).symm
      _ = ∑ j ∈ range u, ∑ i ∈ range n, a i j := sum_comm
      _ ≤ ∑ _j ∈ range u, k := sum_le_sum fun j hj => cols j (mem_range.mp hj)
      _ = k*u := by simp [mul_comm]

/-- Count the same strip after moving its start by one. -/
theorem circle (hu : 0 < u) (q : ℕ) :
    (∑ j ∈ range u, (q+j)/u) = q := by
  induction q with
  | zero =>
    apply sum_eq_zero
    intro j hj
    rw [Nat.zero_add]
    exact Nat.div_eq_of_lt (mem_range.mp hj)
  | succ q ih =>
    have eq := (sum_range_succ (fun j => (q+j)/u) u).symm.trans
      (sum_range_succ' (fun j => (q+j)/u) u)
    simp only [Nat.add_zero,Nat.add_div_right _ hu,ih] at eq
    have change_of_index (j : ℕ) : q+1+j=q+(j+1) := by omega
    simp_rw [change_of_index]
    omega

theorem load_rule (p : Row) (t : ℕ) (hj : j < u) :
    load (tickets u p) t j = (bill t p+j)/u := by
  induction t with
  | zero => simp [load,bill,Nat.div_eq_of_lt hj]
  | succ t ih =>
    have more : bill t p+j ≤ bill (t+1) p+j := by rw [bill_next];omega
    have le : (bill t p+j)/u ≤ (bill (t+1) p+j)/u := Nat.div_le_div_right more
    change bill (t+1) _ = _
    rw [bill_next]
    unfold load at ih
    rw [ih,tickets]
    omega

theorem balanced (p : Row) (n u : ℕ) : evenAt n u p (tickets u p) := by
  intro t _ j hj
  rw [load_rule p t hj]
  have := Nat.div_add_mod (bill t p+j) u
  have := Nat.mod_lt (bill t p+j) (by omega : 0 < u)
  omega

theorem upper (h : price n u k p) : serves n u k p (tickets u p) := by
  obtain ⟨rows,cap⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    have step : bill (i+1) p + j ≤ bill i p+j+u := by
      rw [bill_next];have := rows i hi;omega
    have bound : (bill (i+1) p + j)/u ≤ (bill i p+j+u)/u :=
      Nat.div_le_div_right step
    rw [Nat.add_div_right _ (by omega : 0 < u)] at bound
    unfold tickets
    omega
  · intro i hi
    by_cases h0 : u=0
    · subst u
      have nil := rows i hi
      simp [bill, Nat.eq_zero_of_le_zero nil]
    have hu : 0 < u := by omega
    have eq : (∑ j ∈ range u, (bill (i+1) p + j)/u) =
        ∑ j ∈ range u, ((bill i p+j)/u + tickets u p i j) := by
      apply sum_congr rfl
      intro j _
      have le : bill i p+j ≤ bill (i+1) p+j := by rw [bill_next];omega
      exact (Nat.add_sub_of_le (Nat.div_le_div_right le)).symm
    rw [sum_add_distrib,circle hu,circle hu,bill_next] at eq
    exact (Nat.add_left_cancel eq).symm
  · intro j hj
    rw [load_rule p n hj]
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < u)).mpr
    rw [Nat.succ_mul]
    omega

def share (u : ℕ) (a : Table) (i j : ℕ) : Prop :=
  ∃ x < u, a i x = 1 ∧ a j x = 1

def clash (n u k : ℕ) (p : Row) (a b : Table) : Prop :=
  serves n u k p a ∧ serves n u k p b ∧ evenAt n u p a ∧ evenAt n u p b ∧
  (∀ x < u, load a n x = load b n x) ∧
  ∃ i j, i < j ∧ j < n ∧ share u a i j ∧ ¬share u b i j

theorem floor_of_clash (bad : clash n u k p a b) :
    2 ≤ u ∧ 2 ≤ k ∧ u < bill n p := by
  obtain ⟨ha,hb,even,_,_,i,j,lt,top,⟨x,hx,one,two⟩,miss⟩ := bad
  have hu : 2 ≤ u := by
    by_contra small
    have z : x = 0 := by omega
    subst x
    have eq : u = 1 := by omega
    subst u
    have local_eq (l : ℕ) (hl : l < n) : b l 0 = a l 0 := by
      have eq := (hb.2.1 l hl).trans (ha.2.1 l hl).symm
      simpa [bill] using eq
    exact miss ⟨0,by decide,(local_eq i (by omega)).trans one,(local_eq j top).trans two⟩
  have twice : 2 ≤ load a n x := by
    have sub : ({i,j} : Finset ℕ) ⊆ range n := by
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      exact mem_range.mpr (by omega)
    have bound := sum_le_sum_of_subset_of_nonneg (f := fun r => a r x)
      sub (by intros; omega)
    rw [sum_pair lt.ne,one,two] at bound
    exact bound
  have cap := ha.2.2 x hx
  have low := (even n le_rfl x hx).1
  have := Nat.mul_le_mul_left u twice
  omega

def turn (e : Bool) (j : ℕ) : ℕ :=
  if e then (if j = 0 then 1 else if j = 1 then 0 else j) else j

def play (e : Bool) (u i j : ℕ) : ℕ :=
  if i < u then (if i = turn e j then 1 else 0)
  else (if j=0 then 1 else 0)

theorem play_ok (e : Bool) (hu : 2 ≤ u) (hk : 2 ≤ k) :
    serves (u+1) u k (fun _ => 1) (play e u) ∧
    evenAt (u+1) u (fun _ => 1) (play e u) ∧
    ∀ j < u, load (play e u) (u+1) j = 1 + if j=0 then 1 else 0 := by
  have small (i : ℕ) (h : i < u) : turn e i < u := by
    unfold turn; split_ifs <;> omega
  have reversal (i j : ℕ) : i = turn e j ↔ j = turn e i := by
    unfold turn; split_ifs <;> omega
  have before (t j : ℕ) (ht : t ≤ u) : load (play e u) t j =
      if turn e j < t then 1 else 0 := by
    unfold load bill
    calc
      _ = ∑ i ∈ range t, if i = turn e j then 1 else 0 := by
        apply sum_congr rfl
        intro i hi
        simp [play,lt_of_lt_of_le (mem_range.mp hi) ht]
      _ = _ := by simp
  have endval (j : ℕ) (hj : j < u) : load (play e u) (u+1) j =
      1 + if j=0 then 1 else 0 := by
    have last := before u j le_rfl
    rw [ite_eq_left (small j hj)] at last
    unfold load at *
    rw [bill_next,last]
    simp [play]
  refine ⟨⟨?_,?_,?_⟩,?_,endval⟩
  · intro i _ j _
    unfold play
    split_ifs <;> omega
  · intro i hi
    by_cases h : i < u
    · unfold bill
      calc
        _ = ∑ j ∈ range u, if j = turn e i then 1 else 0 := by
          apply sum_congr rfl
          intro j _
          simp only [play,ite_eq_left h,reversal i j]
        _ = 1 := by simp [small i h]
    · have : 0 < u := by omega
      simp [bill,play,h,this]
  · intro j hj
    rw [endval j hj]
    split <;> omega
  · intro t ht j hj
    have amt : bill t (fun _ => 1) = t := by simp [bill]
    rw [amt]
    rcases eq_or_lt_of_le ht with rfl | prior
    · rw [endval j hj]
      split <;> constructor <;> omega
    · rw [before t j (by omega)]
      have := small j hj
      split <;> constructor <;> omega

theorem first_clash (hu : 2 ≤ u) (hk : 2 ≤ k) :
    clash (u+1) u k (fun _ => 1) (play false u) (play true u) := by
  obtain ⟨a1,a2,a3⟩ := play_ok false hu hk
  obtain ⟨b1,b2,b3⟩ := play_ok true hu hk
  have h : 0 < u := by omega
  refine ⟨a1,b1,a2,b2,fun j hj => (a3 j hj).trans (b3 j hj).symm,
    0,u,h,by omega,⟨0,h,by simp [play,turn,h],by simp [play]⟩,?_⟩
  rintro ⟨j,_,start,finish⟩
  by_cases eq : j=0
  · simp [play,h,eq,turn] at start
  · simp [play,eq] at finish

end Ticket
