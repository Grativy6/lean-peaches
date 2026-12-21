import ClockPair

/- Count the attainable clock readings by a reversible index.
   Row zero has only the quiet point. Row r>0 has r entries. -/
namespace Triangle
open ClockPair
variable {n r f : Nat}

def tri : Nat → Nat
  | 0 => 0
  | i+1 => tri i + (i+1)

def count (n : Nat) := 1 + tri n

def rank (r f : Nat) := tri (r-1) + f

theorem double (n : Nat) : 2*tri n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]
    omega

theorem mono {i j : Nat} (h : i≤j) : tri i ≤ tri j := by
  induction j with
  | zero =>
    have := Nat.eq_zero_of_le_zero h
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · subst i
      exact Nat.le_refl _
    conv => rhs; rw [tri]
    have := ih (by omega)
    omega

theorem strict {i j : Nat} (h : i<j) : tri i < tri j := by
  have q := mono (i:=i+1) h
  rw [tri] at q
  omega

theorem cost (n : Nat) : 2*count n = 2+n*(n+1) := by
  rw [count,Nat.mul_add,double]

theorem below (h : legal n r f) : rank r f ≤ tri r := by
  obtain ⟨_,u,_⟩ := h
  cases r with
  | zero => simp [rank,tri,show f=0 by omega]
  | succ r =>
    rw [rank,Nat.add_sub_cancel]
    conv => rhs; rw [tri]
    omega

theorem within (h : legal n r f) : rank r f < count n := by
  have e := below h
  have v := mono h.1
  unfold count
  omega

theorem ordered {i j} (a : legal n r f) (b : legal n i j) (e : r<i) :
    rank r f < rank i j := by
  have v := below a
  have m := mono (show r ≤ i-1 by omega)
  have p := b.2.2
  conv => rhs; rw [rank]
  omega

theorem unique {i j} (a : legal n r f) (b : legal n i j)
    (e : rank r f = rank i j) : r=i ∧ f=j := by
  have u : r=i := by
    have l : ¬ r<i := fun g => Nat.ne_of_lt (ordered a b g) e
    have m : ¬ i<r := fun g => Nat.ne_of_lt (ordered b a g) e.symm
    omega
  subst i
  exact ⟨rfl,Nat.add_left_cancel e⟩

theorem every {z} (h : z<count n) : ∃ r f, legal n r f ∧ rank r f=z := by
  induction n with
  | zero =>
    have e : z=0 := by simpa [count,tri] using h
    subst z
    exact ⟨0,0,by simp [legal],rfl⟩
  | succ n ih =>
    by_cases low : z<count n
    · obtain ⟨i,j,⟨p,q,u⟩,e⟩ := ih low
      exact ⟨i,j,⟨by omega,q,u⟩,e⟩
    rw [count,tri] at h
    unfold count at low
    refine ⟨n+1,z-tri n,⟨by omega,by omega,by omega⟩,?_⟩
    rw [rank,Nat.add_sub_cancel]
    omega

theorem at_137 (n : Nat) : count n=137 ↔ n=16 := by
  have e : tri 16=136 := by decide
  constructor
  · intro q
    rw [count] at q
    have l : ¬n<16 := fun h => by have := strict h;omega
    have u : ¬16<n := fun h => by have := strict h;omega
    omega
  · rintro rfl
    decide

/-- For any fixed last label every serial in the range is reached,
    independently of the alphabet size as soon as there are two labels. -/
theorem witnessed {k} (hk : 2≤k) (a : Fin k) {z} :
    (∃ h : List (Fin k), h.length=n ∧ rank (Arrival.since a h) (Events.changes a h)=z) ↔
    z < count n := by
  constructor
  · rintro ⟨h,rfl,rfl⟩
    exact within (bounds a h)
  intro u
  obtain ⟨i,j,p,e⟩ := every u
  obtain ⟨h,l,x,y⟩ := (ClockPair.all hk a _ _ _).mpr p
  exact ⟨h,l,by rw [x,y,e]⟩

theorem seventeen (a : Fin 17) (z : Nat) :
    (∃ h : List (Fin 17), h.length=16 ∧
      rank (Arrival.since a h) (Events.changes a h)=z) ↔ z < 137 := by
  rw [witnessed (by decide),(at_137 16).mpr rfl]

end Triangle
