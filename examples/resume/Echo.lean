import KeepGoing

/- What if the transcript itself is a clock?
   An increment is true progress between delivered reports. Zero means
   a contiguous duplicate. The source can see the true progress counter. -/
namespace Echo
open KeepGoing

def record {A : Type} (tag : Nat → A) (t : Nat) : List Nat → List A
  | [] => []
  | h::tail => tag (t+h) :: record tag (t+h) tail

def unpack (modulus last : Nat) : List Nat → List Nat
  | [] => []
  | v::vs => (v+modulus-last)%modulus :: unpack modulus v vs

theorem difference {m d : Nat} (t : Nat) (h : d < m) :
    ((t+d)%m + m - t%m)%m = d := by
  have hm : 0 < m := by omega
  have small := Nat.mod_lt t hm
  have ev := Nat.mod_add_div t m
  rw [show (t+d)%m + m - t%m = (t+d)%m + (m - t%m) by omega, Nat.mod_add_mod]
  have eq : t+d+(m-t%m) = d + m*(t/m + 1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem exact_increments {m : Nat} (t : Nat) (steps : List Nat)
    (h : ∀ k ∈ steps, k < m) :
    unpack m (t%m) (record (fun n => n%m) t steps) = steps := by
  induction steps generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [record, unpack, difference t (h x (by simp))]
    exact congrArg (List.cons x) (ih (t+x) (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- For the lower bound even non-modular encodings must distinguish all
first jumps, since an admissible transcript can end after that report. -/
def Sufficient (maxJump m : Nat) : Prop :=
  ∃ tag : Nat → Fin m, ∀ (steps other : List Nat),
    (∀ k ∈ steps, k ≤ maxJump) → (∀ k ∈ other, k ≤ maxJump) →
    record tag 0 steps = record tag 0 other → steps = other

theorem price (j m : Nat) : Sufficient j m ↔ j+1 ≤ m := by
  constructor
  · rintro ⟨tag,ok⟩
    apply labels (fun x : Fin (j+1) => tag x.val)
    intro a b eq
    change tag a.val = tag b.val at eq
    have same : record tag 0 [a.val] = record tag 0 [b.val] := by simp [record,eq]
    have step := ok [a.val] [b.val] (by simp; omega) (by simp; omega) same
    exact Fin.ext (List.cons.inj step).1
  · intro h
    have hm : 0 < m := by omega
    let tag : Nat → Fin m := fun n => ⟨n%m,Nat.mod_lt _ hm⟩
    have read (steps : List Nat) (t : Nat) :
        (record tag t steps).map Fin.val = record (fun n => n%m) t steps := by
      induction steps generalizing t with
      | nil => rfl
      | cons x xs ih =>
        rw [record,record, List.map_cons, ih]
    refine ⟨tag,?_⟩
    intro a b ha hb same
    have obs := congrArg (List.map Fin.val) same
    rw [read, read] at obs
    have ua := exact_increments (m:=m) 0 a (fun x hx => Nat.lt_of_le_of_lt (ha x hx) h)
    have ub := exact_increments (m:=m) 0 b (fun x hx => Nat.lt_of_le_of_lt (hb x hx) h)
    rw [obs] at ua
    exact ua.symm.trans ub

def clean : List Nat := List.replicate 13 1
def copied : List Nat := List.replicate 12 1 ++ [0]

theorem thirteen_fours :
    record seen17 0 clean = List.replicate 13 4 ∧
    record seen17 0 copied = List.replicate 13 4 ∧
    seen17 (clean.sum+1) = 5 ∧ seen17 (copied.sum+1) = 4 := by decide +kernel

theorem marker_repairs :
    record (fun n => n%2) 0 clean ≠ record (fun n => n%2) 0 copied ∧
    record (fun n => n%2) 0 [0] = record (fun n => n%2) 0 [2] := by decide

theorem no_decoder :
    ¬ ∃ answer : List Nat → Nat,
      answer (record seen17 0 clean) = seen17 (clean.sum+1) ∧
      answer (record seen17 0 copied) = seen17 (copied.sum+1) := by
  rintro ⟨a,h,k⟩
  obtain ⟨f,g,x,y⟩ := thirteen_fours
  rw [f,x] at h
  rw [g,y] at k
  omega

end Echo

#print axioms Echo.price
#print axioms Echo.thirteen_fours
#print axioms Echo.no_decoder
