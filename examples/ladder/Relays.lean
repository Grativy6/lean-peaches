import TakeApart

namespace Ladder
open Mixed ExactCut

/-- The reflection of Mixed.relay, with the two end questions listed
in increasing order. -/
def reverseRelay (m : ℕ) :=
  [3*m+1,3*m+1,3*m+1,m+1,m,m,m,m,1,1,4*m,4*m,2*m+1,2*m,2*m+2,m-1]

def twins (m p q : ℕ) := times (relay m) p ++ times (reverseRelay m) q

structure Loads (m p q : ℕ) (ys : List ℕ) : Prop where
  length : ys.length = 16*(p+q)
  a : ys.count 1 = 2*(p+q)
  b : ys.count (4*m) = 2*(p+q)
  c : ys.count (2*m) = p+q
  d : ys.count (2*m+1) = p+q
  u : ys.count m = 3*p+4*q
  v : ys.count (3*m+1) = 4*p+3*q
  toRight : ys.count (3*m) = p
  toLeft : ys.count (m+1) = q
  l₁ : ys.count (2*m-1) = p
  l₂ : ys.count (3*m+2) = p
  r₁ : ys.count (2*m+2) = q
  r₂ : ys.count (m-1) = q

variable {m p q : ℕ} {ys : List ℕ}

theorem loads (hm : 4 ≤ m) (p q : ℕ) : Loads m p q (twins m p q) := by
  constructor
  · rw [twins,List.length_append,length_times,length_times]
    change 16*p+16*q=_
    omega
  all_goals
    rw [twins,List.count_append,count_times,count_times]
    simp (disch := omega) [relay,rest,rails,reverseRelay]
  all_goals omega

theorem guard_pairs (hm : 4 ≤ m) (xs : List ℕ) :
    xs.count (2*m-1) + xs.count (m-1) ≤ charge (low m) xs ∧
    xs.count (3*m+2) + xs.count (2*m+2) ≤ charge (high m) xs := by
  constructor
  · apply both (by omega) <;> unfold low <;> omega
  apply both (by omega) <;> unfold high <;> omega

theorem sides (hm : 4 ≤ m) (w : Loads m p q ys) :
    charge (low m) ys = p+q ∧ charge (high m) ys = p+q := by
  have budget := bound (used m) ys
  rw [total (by omega : 3 ≤ m)] at budget
  obtain ⟨a,b,c,d⟩ := unpack (by omega : 3 ≤ m) ys
  obtain ⟨l,h⟩ := guard_pairs hm ys
  rcases w with ⟨len,u,v,x,y,one,two,r,s,l₁,l₂,r₁,r₂⟩
  omega

theorem ports {x : ℕ} (mem : x ∈ twins m p q) :
    x=1 ∨ x=4*m ∨ x=2*m ∨ x=2*m+1 ∨ x=m ∨ x=3*m+1 ∨
    x=3*m ∨ x=m+1 ∨ x=2*m-1 ∨ x=3*m+2 ∨ x=2*m+2 ∨ x=m-1 := by
  rcases List.mem_append.mp mem with h|h
  · have t := in_times _ h
    simp [relay,rest,rails] at t
    tauto
  have t := in_times _ h
  simp [reverseRelay] at t
  tauto
end Ladder
