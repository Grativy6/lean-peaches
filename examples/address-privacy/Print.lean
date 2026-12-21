import Meter

/- Realize a layout by writing into the current block for a change,
   and holding the previous address for an unchanged answer. -/
namespace Print
open Meter Blocks
variable {k n : Nat} (B : Layout k n)

def emit : List (Fin k) → Nat
  | [] => 0
  | a::h => if h.head?=some a then emit h else B.site h.length a

theorem earlier (a : Fin k) (h : List (Fin k)) :
    ∃ t, t≤h.length ∧ emit B (a::h) = B.site t a := by
  induction h with
  | nil => exact ⟨0,Nat.le_refl _,by simp [emit]⟩
  | cons b h ih =>
    by_cases eq : a=b
    · subst b
      obtain ⟨t,p,e⟩ := ih
      exact ⟨t,by simp only [List.length_cons];omega,by rw [emit];simpa using e⟩
    · exact ⟨_,Nat.le_refl _,by simp [emit,Ne.symm eq]⟩

def device : Device k n where
  out := emit B
  faithful a b h g p q e := by
    obtain ⟨i,l,x⟩ := earlier B a h
    obtain ⟨j,m,y⟩ := earlier B b g
    exact distinct B (Nat.le_trans l p) (Nat.le_trans m q) (x.symm.trans (e.trans y))
  up a h p := by
    cases h with
    | nil => exact Nat.zero_le _
    | cons b h =>
      conv => rhs; rw [emit]
      split
      · exact Nat.le_refl _
      obtain ⟨t,l,e⟩ := earlier B b h
      rw [e]
      exact crosses B (by simp only [List.length_cons];omega) p b a
  still a h _ := by simp [emit]

theorem visible {z a} (h : final (device B) a z) : z ∈ places B a n := by
  obtain ⟨g,l,e⟩ := h
  obtain ⟨t,u,p⟩ := earlier B a g
  exact (contains _ _ (Nat.le_refl n) _).mpr ⟨t,by omega,p.symm.trans e⟩

/-- All sites occur. Request each previous block's last label
    to reach the desired block, then name its chosen label. -/
def leading : Nat → List (Fin k)
  | 0 => []
  | t+1 => B.edge t :: leading t

theorem length (t : Nat) : (leading B t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [leading,List.length_cons,ih]

theorem land {t} (p : t≤n) (a : Fin k) :
    emit B (a::leading B t) = B.site t a := by
  induction t generalizing a with
  | zero => simp [leading,emit]
  | succ t ih =>
    rw [emit,length]
    split
    · rename_i g
      have e : B.edge t=a := by simpa [leading] using g
      subst a
      rw [leading,ih (by omega),B.contact t (by omega)]
    rfl

theorem exact_sites {z a} :
    final (device B) a z ↔ z ∈ places B a n := by
  refine ⟨visible B,?_⟩
  intro h
  obtain ⟨t,l,g⟩ := (contains _ _ (Nat.le_refl n) _).mp h
  have e : (device B).out (a::leading B t) = z := (land B l a).trans g
  rw [← e]
  exact extend _ _ (by rwa [length])

theorem budget (c : Fin k → Nat) :
    fits (device B) c ↔ ∀ a, n+1 ≤ c a + Turns.uses B.edge n a := by
  constructor
  · intro h a
    obtain ⟨xs,len,r⟩ := h a
    have sub : places B a n ⊆ xs := fun z p => r z ((exact_sites B).mpr p)
    have u := (no_duplicates _ _ (Nat.le_refl n)).length_le_of_subset sub
    have g := count B a n
    omega
  · intro h a
    have e := count B a n
    have u := h a
    exact ⟨places B a n,by omega,fun _ p => visible B p⟩

end Print
