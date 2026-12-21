import Restore

/- Only the two clocks, the fixed final letter and the uniform
   binary history model. No physical target appears in this module. -/
namespace Readings
open Arrival Events Pascal Weights

abbrev Point := Nat × Nat

def observe (a : Fin 2) (w : List (Fin 2)) : Point := (since a w,changes a w)

def mass (a : Fin 2) (n : Nat) (cells : List Point) :=
  tally n fun w => if observe a w ∈ cells then 1 else 0

theorem add (n : Nat) (f g : List (Fin 2) → Nat) :
    tally n (fun w => f w + g w)=tally n f+tally n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,tally,← Counts.plus]
    apply congrArg Counts.total
    funext a
    exact ih (fun w => f (a::w)) (fun w => g (a::w))

theorem none (a : Fin 2) (n : Nat) : mass a n [] = 0 := by
  simp [mass,Pascal.all]

theorem include_one (a : Fin 2) (n : Nat) (x : Point) {xs : List Point} (fresh : x ∉ xs) :
    mass a n (x::xs)=atPoint a n x.1 x.2 + mass a n xs := by
  unfold mass atPoint
  rw [← add]
  apply Pascal.ext
  intro w _
  obtain ⟨r,f⟩ := x
  by_cases eq : observe a w=(r,f)
  · have e := Prod.mk.inj eq
    simp [observe,fresh,e.1,e.2]
  have ne : ¬ (since a w=r ∧ changes a w=f) := fun v => eq (Prod.ext v.1 v.2)
  simp [eq,ne]

def diagonal (n : Nat) := (List.range (n+1)).map fun i => (i,i)

theorem exactly (n r f : Nat) (len : r≤n) :
    (r,f) ∈ diagonal n ↔ r=f := by
  rw [diagonal,List.mem_map]
  constructor
  · rintro ⟨_,_,e⟩
    cases e
    rfl
  · rintro rfl
    exact ⟨_,List.mem_range.mpr (by omega),rfl⟩

theorem each (a : Fin 2) {n i} (le : i≤n) :
    atPoint a n i i=1 := by
  cases i with
  | zero => exact quiet _ _
  | succ i => rw [binary a le,Restore.diagonal]

theorem number (a : Fin 2) {n t} (le : t≤n) :
    mass a n (diagonal t)=t+1 := by
  induction t with
  | zero =>
    change mass a n [(0,0)]=1
    rw [include_one a n _ (by simp),none]
    exact quiet a n
  | succ t ih =>
    have perm : diagonal (t+1) = diagonal t ++ [(t+1,t+1)] := by
      rw [diagonal,diagonal,List.range_succ (n:=t+1),List.map_append]
      rfl
    have rearrange : mass a n (diagonal (t+1)) = mass a n ((t+1,t+1)::diagonal t) := by
      rw [perm]
      apply Pascal.ext
      intro w _
      simp [or_comm]
    have fresh : (t+1,t+1) ∉ diagonal t := by
      intro g
      obtain ⟨i,h,e⟩ := List.mem_map.mp g
      have l := List.mem_range.mp h
      have q := (Prod.mk.inj e).1
      omega
    rw [rearrange,include_one _ _ _ fresh,ih (by omega)]
    change atPoint a n (t+1) (t+1) + (t+1) = _
    rw [each a le]
    omega

theorem agree (a : Fin 2) (n : Nat) :
    tally n (fun w => if since a w=changes a w then 1 else 0)=n+1 := by
  rw [← number a (Nat.le_refl n)]
  apply Pascal.ext
  intro w len
  have h := index a w
  have p := exactly n (since a w) (changes a w) (by omega)
  simp only [observe,p]

theorem checks (a : Fin 2) :
    Triangle.count 16=137 ∧
    tally (k:=2) 16 (fun _ => 1)=65536 ∧
    tally 16 (fun w => if since a w=changes a w then 1 else 0)=17 :=
  ⟨(Triangle.at_137 16).mpr rfl,by rw [Pascal.all],agree a 16⟩

end Readings
