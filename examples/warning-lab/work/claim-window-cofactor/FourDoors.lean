import HalfwayAgain
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

open Window.Warning.Lift

/-- The last entry is a=2 with the other possible four-bit ending. -/
def door (i : Fin 4) : Fin 16 := if i.val=3 then 10 else ⟨i.val+1,by omega⟩
def pick (n : ℕ) : Fin 4 :=
  if n%16=1 then 0 else if n%16=2 then 1 else if n%16=3 then 2 else 3

def continuation (n : ℕ) := Later n ∨
  (n≠33 ∧ 16<n ∧ ∃ p e : ℕ, p.Prime ∧ 0<e ∧ Far 16 32 p ∧ ways n 16=2^(32*p^e))

theorem ticket (h : continuation n) :
    Extra n 16 ∧ n≠33 ∧ n%16=(door (pick n)).val := by
  have all : Extra n 16 ∧ n≠33 ∧ (n%16=1 ∨ n%16=2 ∨ n%16=3 ∨ n%16=10) := by
    rcases h with v|⟨ne,lo,p,e,hp,_,big,eq⟩
    · exact ⟨v.paid,v.1,v.endings⟩
    exact ⟨(power_iff ..).mpr ⟨lo,_,eq⟩,ne,Or.inl (return33 hp big lo ne eq).1⟩
  refine ⟨all.1,all.2.1,?_⟩
  unfold pick
  rcases all.2.2 with a|a|a|a <;> rw [a] <;> decide

theorem collision (x : continuation n) (z : continuation y) (same : pick n=pick y) : n=y := by
  obtain ⟨a,b,c⟩ := ticket x
  obtain ⟨u,v,w⟩ := ticket z
  rw [same] at c
  exact Window.Slots.low_four n y a u b v (c.trans w.symm)

theorem early (x : Later n) (z : Later y) (same : n%16=y%16) : n=y :=
  Window.Slots.low_four n y x.paid z.paid x.1 z.1 same

theorem exactly_when (xs : 1≤a) (ys : a≤3) (lt : n≠33) (h : Tracks n a)
    (other : 1≤b) (ys' : b≤3) (h' : Tracks n b) : a=b :=
  (label xs ys lt h).1.symm.trans (label other ys' lt h').1

theorem branch (h : continuation n) :
    n ≡ seed33 (door (pick n)) [MOD 2^37] := by
  obtain ⟨hit,off,whereAt⟩ := ticket h
  have f : Window.Warning.Lift.branch 4 n=door (pick n) := Fin.ext whereAt
  rw [←f]
  exact Window.Signs.base_digits hit off

def rows : Set ℕ := {n | 16<n ∧
   ∃ a p e : ℕ, 1≤a ∧ a≤3 ∧ p.Prime ∧ 0<e ∧
     (∑ j∈range 17,n.choose j)=2^(a*p^e)}

theorem member : n∈rows ↔ n=33 ∨ Later n := by
  constructor
  · rintro ⟨h,a,p,e,pa,le,t,k,f⟩
    by_cases v : n=33
    · exact Or.inl v
    exact Or.inr ⟨v,a,pa,le,(Tracks.ordinary ..).mpr ⟨h,p,e,t,k,f⟩⟩
  rintro (rfl|⟨_,a,pa,le,f⟩)
  · exact ⟨by decide,1,2,5,by decide,by decide,by decide,by decide,
      by rw [←show ways 33 16=_ from Window.Center.standard_count 33 16];exact (odd_half 16).1⟩
  obtain ⟨h,p,e,u,v,g⟩ := (Tracks.ordinary ..).mp f
  exact ⟨h,a,p,e,pa,le,u,v,g⟩

def allRows : Set ℕ := {n | n=33 ∨ continuation n}

theorem cover : rows ⊆ allRows := by
  intro i hi
  exact (member.mp hi).imp_right Or.inl

def label5 (n : ℕ) : Fin 5 := if n=33 then 4 else (pick n).castSucc

theorem inject : Set.InjOn label5 allRows := by
  intro x hx y hy h
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · rfl
  · rw [label5,ite_eq_left rfl,label5,ite_eq_right (ticket hy).2.1] at h
    have v := congrArg Fin.val h
    change 4=(pick y).val at v;omega
  · rw [label5,ite_eq_right (ticket hx).2.1,label5,ite_eq_left rfl] at h
    have v := congrArg Fin.val h
    change (pick x).val=4 at v;omega
  rw [label5,ite_eq_right (ticket hx).2.1,label5,ite_eq_right (ticket hy).2.1] at h
  exact collision hx hy (Fin.ext (congrArg (fun t : Fin 5 => t.val) h))

theorem totals : rows.Finite ∧ 1≤rows.ncard ∧ rows.ncard≤5 ∧
    allRows.Finite ∧ allRows.ncard≤5 := by
  have sub : Set.MapsTo label5 allRows Set.univ := fun _ _ => trivial
  have f := Set.Finite.of_injOn sub inject (Set.finite_univ)
  have bound : allRows.ncard≤5 := by
    simpa using (Set.ncard_le_ncard_of_injOn label5 sub inject (Set.finite_univ))
  have ok := f.subset cover
  exact ⟨ok,(Set.ncard_pos ok).mpr ⟨33,member.mpr (Or.inl rfl)⟩,
    (Set.ncard_le_ncard cover f).trans bound,f,bound⟩

end Window.Cofactor
