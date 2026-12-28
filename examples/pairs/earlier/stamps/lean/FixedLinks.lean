import RankBand
namespace Stamp
open EveryTimestamp
abbrev Link := Nat → Nat
def uncertain {n : Nat} (a b : Order n) (f : Link) (i : Nat) :=
  a.r i≤f i ∧ f i<b.r i
def change {n : Nat} (a b : Order n) (f : Link) (i : Nat) :=
  if a.r i≤f i ∧ f i<b.r i then 1 else 0
def fixed {n : Nat} (a b : Order n) (f : Link) (k : Nat) :=
  ∃ r, inside a b r ∧ score r f=k
def stable {n : Nat} (a b : Order n) :=
  ∀ f, Matching n f → score a f=score b f

variable {n k m x y i j : Nat} {a b r : Order n} {f : Link}

theorem monotone (h : before a b) (f : Link) : score b f≤score a f := by
  have hsum (k : Nat) (le : k≤n) :
      total k (fun i => bit (b.r i≤f i))≤total k (fun i => bit (a.r i≤f i)) := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [total,total]
      apply Nat.add_le_add (ih (by omega))
      have := h k le
      unfold bit;split <;> split <;> omega
  exact hsum n (Nat.le_refl _)

theorem ledger (h : before a b) (f : Link) (k : Nat) :
    score (mix a b h k) f=score b f+total (min n k) (change a b f) := by
  have aux (m : Nat) (le : m≤n) :
      total m (fun i => bit ((mix a b h k).r i≤f i))=
      total m (fun i => bit (b.r i≤f i))+total (min m k) (change a b f) := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [total,total,ih (by omega)]
      by_cases cut : m<k
      · rw [Nat.min_eq_left (show m+1≤k by omega),Nat.min_eq_left (by omega : m≤k),total]
        have old := h m le
        have add : bit ((mix a b h k).r m≤f m)=bit (b.r m≤f m)+change a b f m := by
          simp only [mix,cut,↓reduceIte,bit,change];split <;> split <;> split <;> omega
        omega
      · rw [Nat.min_eq_right (by omega : k≤m),Nat.min_eq_right (by omega : k≤m+1)]
        simp only [mix,cut,↓reduceIte];omega
  exact aux n (Nat.le_refl _)

theorem fullChange (h : before a b) (f : Link) :
    score a f=score b f+total n (change a b f) := by
  have e : ∀ m,m≤n → total m (fun i => bit (a.r i≤f i))=
      total m (fun i => bit ((mix a b h n).r i≤f i)) := by
    intro m le
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [total,total,ih (by omega)]
      simp only [mix,show m<n by omega,↓reduceIte]
  have p : score a f=score (mix a b h n) f := e n (Nat.le_refl _)
  rw [p,ledger,Nat.min_self]

theorem increment (h : before a b) (f : Link) (lt : i<n) :
    score (mix a b h (i+1)) f=score (mix a b h i) f+change a b f i := by
  rw [ledger,ledger,Nat.min_eq_right lt,Nat.min_eq_right (Nat.le_of_lt lt),total,Nat.add_assoc]

theorem reach (p : Link) (unit : ∀ i,p i≤1) (le : y≤total m p) :
    ∃ i,i≤m ∧ total i p=y := by
  induction m with
  | zero => exact ⟨0,by decide,by rw [total] at *;omega⟩
  | succ m ih =>
    by_cases lo : y≤total m p
    · obtain ⟨i,hi,eq⟩ := ih lo
      exact ⟨i,by omega,eq⟩
    have := unit m
    exact ⟨m+1,Nat.le_refl _,by rw [total] at le ⊢;omega⟩

theorem rangeFixed (h : before a b) (f : Link) (k : Nat) :
    fixed a b f k ↔ score b f≤k ∧ k≤score a f := by
  constructor
  · rintro ⟨r,⟨l,u⟩,rfl⟩
    exact ⟨monotone u _,monotone l _⟩
  rintro ⟨lo,hi⟩
  rw [fullChange h f] at hi
  obtain ⟨i,cap,eq⟩ := reach (m:=n) (y:=k-score b f) (change a b f)
     (fun i => by unfold change;split <;> omega) (by omega)
  exact ⟨_,between h i,by rw [ledger,Nat.min_eq_right cap];omega⟩

theorem mate (l : i<n) (u : j<n) : ∃ f, Matching n f ∧ f i=j := by
  by_cases h : j≤i
  · exact ⟨_,shift_matching (k:=i-j) (by omega),by unfold shift;split <;> omega⟩
  exact ⟨_,shift_matching (k:=n-j+i) (by omega),by unfold shift;split <;> omega⟩

theorem toggle (h : before a b) (lt : i<n) (diff : a.r i<b.r i) :
    ∃ f, Matching n f ∧ score (mix a b h (i+1)) f=score (mix a b h i) f+1 := by
  have cap := b.bound i lt
  obtain ⟨f,ok,eq⟩ := mate lt (show a.r i<n by omega)
  refine ⟨f,ok,?_⟩
  rw [increment h f lt]
  simp [change,eq,diff]

theorem rigid (h : before a b) : stable a b ↔ ∀ i,i<n → a.r i=b.r i := by
  constructor
  · intro all i lt
    have := h i lt
    by_cases eq : a.r i=b.r i
    · exact eq
    obtain ⟨f,ok,flip⟩ := toggle h lt (by omega)
    have := monotone (between h (i+1)).1 f
    have := monotone (between h i).2 f
    have := all f ok
    omega
  intro eq f _
  have back : before b a := fun i lt => Nat.le_of_eq (eq i lt).symm
  exact Nat.le_antisymm (monotone back _) (monotone h _)
end Stamp
