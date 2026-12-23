import Stamp
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

open Window.Signs

def oddMod (a : ℕ) :=
  if a=1 ∨ a=2 ∨ a=12 ∨ a=13 then 6435
  else if a=10 ∨ a=11 then 495
  else if a=6 ∨ a=7 then 15 else 45

def Preserves (a s r : ℕ) :=
  s%8=a%8 ∧ r%15=a%15 ∧ (a%2=1 ∨ a%8=0 → s=a%16) ∧
  r%(oddMod a)=a%(oddMod a) ∧ (a=2 → r=2) ∧ (a=3 → r=3 ∨ r=6033)

instance (a s r : ℕ) : Decidable (Preserves a s r) := by unfold Preserves;infer_instance

def problemGap (a c d : ℕ) :=
  (diff (c+1) d).gcd (diff (along (d-1) 16).2 (2^a))

def extra (a : ℕ) : List ℕ :=
  if a=2 then [17,23,29,31,41,43,73,89,127,307,5693,8191]
  else [17,23,31,89]

def permit (a s r c d : ℕ) : Bool :=
  if c∣720720*(2^a-1) ∧ d∣1680*(2^a-1) ∧ c.gcd d=1 ∧
      c.gcd (16*6435) = fixedPart s r ∧ d.gcd (16*6435)=fixedPart (s+1) (r+1) then
    decide ((c=a ∧ d=a+1) ∨ problemGap a c d ∣ 720720^64*(extra a).prod)
  else true

def pairCheck (a s r : ℕ) := (possible a s r).all fun c =>
    (possible a (s+1) (r+1)).all fun d => permit a s r c d

def onList (o : ℕ) := if o=0 then [2,4,6,8,10,12,14,16] else [1,3,5,7,9,11,13,15]

def test (o r : ℕ) := (stages o r).all fun s =>
  pairCheck (o+2) s r && (onList o).all (fun a => decide (stamp s r a → Preserves a s r))

def verify (i j : ℕ) := (List.range j).all fun m =>
  test 0 (i+m) && test 1 (i+m)

theorem part_spec (h : verify i j=true) (lo : i≤r) (hi : r < i+j) :
    test 0 r=true ∧ test 1 r=true := by
  have f := List.all_eq_true.mp h (r-i) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo,Bool.and_eq_true] using f

theorem both (h : test 0 r=true ∧ test 1 r=true)
    {s : ℕ} (mem : s∈stages (a%2) r) :
    pairCheck (a%2+2) s r=true ∧ ∀ t∈onList (a%2), stamp s r t → Preserves t s r := by
  have ok : test (a%2) r=true := by
    rcases Nat.mod_two_eq_zero_or_one a with q|q
    · rw [q];exact h.1
    rw [q];exact h.2
  have good := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)
  exact ⟨good.1,fun _ m => of_decide_eq_true (List.all_eq_true.mp good.2 _ m)⟩

end Window.Cofactor
