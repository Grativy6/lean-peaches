import Waiting

/-! When a row dropped at the second visit can first change a verdict.
The question is the number at that visit. Later observations are common
to all candidates. Only the cost of travel is charged. -/
namespace PrimeWorkshop.Waiting
open CleanPeaches.FirstDifferent

def paid (m x : ℕ) := min (gap 10 x) (gap (3*m+4) x)
def fare (m : ℕ) (w : List Bool) (x : ℕ) := paid m x + price m w x
def pair (m : ℕ) := [13,3*m]
def triple (m : ℕ) := [13,m+10,3*m]

theorem marked (m : ℕ) (base : 30 ≤ m) (w : List Bool) :
    fare m w 13 = 3*swaps false w + 3 ∧
    fare m w (3*m) = min (4*swaps false w + 4) (3*swaps false w + (3*m-9)) ∧
    fare m w (m+10) = (if swaps false w = 0 then m else 3*swaps false w + (2*m-3)) ∧
    fare m w (m+10) ≤ fare m w (m+11) ∧ fare m w (m+10) ≤ fare m w (m+22) := by
  obtain ⟨_,_,l,x,y,z,r⟩ := table m base w
  simp only [fare,paid,gap,l,x,y,z,r]
  split <;> omega

theorem save (m : ℕ) (base : 30 ≤ m) (w : List Bool) :
    Equivalent (fare m w) id (locations m false) (triple m) := by
  obtain ⟨l,_,a,k,j⟩ := marked m base w
  have small : fare m w 13 ≤ fare m w (m+10) := by split at a <;> omega
  have discard (v : ℕ) (h : fare m w (m+10) ≤ fare m w v)
      (b : ℕ) (le : fare m w v ≤ b) (e : Option ℕ) :
      has (fare m w) id (triple m) b e := by
    by_cases test : e = some 13
    · exact ⟨m+10,by simp [triple],h.trans le,by simp [test];omega⟩
    exact ⟨13,by simp [triple],small.trans (h.trans le),Ne.symm test⟩
  intro b e
  constructor
  · rintro ⟨v,h,le,ne⟩
    by_cases ht : v ∈ triple m
    · exact ⟨v,ht,le,ne⟩
    have rest : v = m+11 ∨ v = m+22 := by
      simp [locations] at h
      simp [triple] at ht
      tauto
    rcases rest with rfl|rfl
    · exact discard _ k b le e
    · exact discard _ j b le e
  · rintro ⟨v,h,le,ne⟩
    exact ⟨v,by simp [locations];simp [triple] at h;tauto,le,ne⟩

theorem exact_switch (m : ℕ) (base : 30 ≤ m) (w : List Bool) :
    Equivalent (fare m w) id (locations m false) (pair m) ↔
      swaps false w < 2*m-6 := by
  obtain ⟨l,r,x,_,_⟩ := marked m base w
  have switch : fare m w (3*m) ≤ fare m w (m+10) ↔ swaps false w < 2*m-6 := by
    split at x <;> omega
  rw [←switch]
  constructor
  · intro ok
    have yes : has (fare m w) id (locations m false) (fare m w (m+10)) (some 13) :=
      ⟨m+10,by simp [locations],le_rfl,by simp; omega⟩
    obtain ⟨v,h,le,ne⟩ := (ok _ _).mp yes
    simp [pair] at h
    rcases h with rfl|rfl
    · exact False.elim (ne rfl)
    exact le
  intro better b e
  constructor
  · intro good
    obtain ⟨v,h,le,ne⟩ := (save m base w _ _).mp good
    have lo : fare m w 13 ≤ fare m w (3*m) := by omega
    simp [triple] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨_,by simp [pair],le,ne⟩
    · by_cases t : e = some 13
      · exact ⟨3*m,by simp [pair],better.trans le,by simp [t];omega⟩
      exact ⟨13,by simp [pair],lo.trans (better.trans le),Ne.symm t⟩
    · exact ⟨_,by simp [pair],le,ne⟩
  · rintro ⟨v,h,le,ne⟩
    exact ⟨v,by simp [locations];simp [pair] at h;tauto,le,ne⟩

def alternating : ℕ → Bool → List Bool
  | 0,_ => []
  | n+1,g => (!g) :: alternating n (!g)

theorem changes_le (w : List Bool) (g : Bool) : swaps g w ≤ w.length := by
  induction w generalizing g with
  | nil => simp [swaps]
  | cons h w ih =>
    have := ih h
    rw [swaps,List.length_cons]
    split <;> omega

theorem all_switch (n : ℕ) (g : Bool) :
    (alternating n g).length = n ∧ swaps g (alternating n g) = n := by
  induction n generalizing g with
  | zero => simp [alternating,swaps]
  | succ n ih =>
    obtain ⟨e,t⟩ := ih (!g)
    simp [alternating,swaps,e,t,Nat.add_comm]

theorem horizon (m : ℕ) (base : 30 ≤ m) (n : ℕ) :
    (∀ w : List Bool, w.length ≤ n → Equivalent (fare m w) id (locations m false) (pair m)) ↔
      n < 2*m-6 := by
  constructor
  · intro all
    obtain ⟨e,t⟩ := all_switch n false
    exact t ▸ (exact_switch m base _).mp (all _ e.le)
  · intro lt w n'
    exact (exact_switch m base _).mpr (((changes_le w false).trans n').trans_lt lt)

end PrimeWorkshop.Waiting
