import FourAddresses

namespace FourAddresses
open Seven MissingReply

def batch (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => 1 :: 4*m :: m :: (3*m+1) :: batch m n

theorem length_batch (m n : ℕ) : (batch m n).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [batch,ih]; omega

theorem head (x y : ℕ) (xs : List ℕ) :
    copies (y::xs) x = copies xs x + if y = x then 1 else 0 := by
  by_cases h : y = x <;> simp [copies,h]

theorem count_batch {m x : ℕ} (n : ℕ) (hx : x ∈ four m) : n ≤ copies (batch m n) x := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [batch,head]
    simp [four] at hx
    split_ifs <;> omega

theorem allowance {m : ℕ} (hm : 2 ≤ m) (xs : List ℕ) :
    copies xs 1 + copies xs (4*m) + copies xs m + copies xs (3*m+1) ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [head,List.length_cons]
    split_ifs <;> omega

theorem price {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) (small : d < 2*m) (e f : ℕ) :
    IsLeast {n | ∃ xs : List ℕ, xs.length = n ∧ worksOn m d xs e f} (4*gap e f) := by
  refine ⟨⟨batch m (gap e f),length_batch m _,(criterion hm hd small _).mpr
    (fun _ hx => count_batch _ hx)⟩,?_⟩
  rintro _ ⟨xs,rfl,ok⟩
  have all := need hm hd ok
  have a := all 1 (by simp [four])
  have b := all (4*m) (by simp [four])
  have c := all m (by simp [four])
  have z := all (3*m+1) (by simp [four])
  have len := allowance hm xs
  omega

theorem too_late {m d : ℕ} (hm : 2 ≤ m) (large : 2*m ≤ d) (e f : ℕ) (xs : List ℕ) :
    ¬ worksOn m d xs e f := by
  obtain ⟨r,a,b⟩ := (priceCrossover m hm d).mpr large
  intro ok
  have h := (target_iff (@truth m d) label xs e f).mp ok ⟨(1,r),a⟩ ⟨(2,r),b⟩
    (by decide : (1:Model) ≠ 2)
  change gap e f ≤ (xs.filter fun x => answer r x != answer r x).length at h
  simp [gap] at h

theorem twelve {d : ℕ} (hd : 2 ≤ d) (small : d ≤ 31) :
    IsLeast {n | ∃ xs : List ℕ, xs.length = n ∧ worksOn 16 d xs 0 1} 12 :=
  price (m:=16) (by decide) hd (by omega) 0 1
end FourAddresses
