import SmallMessages

namespace StarLabels
open Layouts Candidates Inspect SmallMessages
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192


-- The bit for Xi has value 2^(i-1). With five candidates the unique
-- winning five meets each core in one label. Known singletons use 0.
def spot (t : Code) := if multiplicity t.1 == 1 then 0 else
  t.2 &&& ((hits t.1).headD 0)

def paint (x : Nat) : Nat :=
  if x == 2 || x == 256 then 1 else if x == 4 then 2 else
  if x == 16 then 3 else if x == 64 then 4 else if x == 128 then 5 else
  if x == 512 then 6 else if x == 1024 then 7 else 0

def flag (t : Code) := paint (spot t)
def back (u c : Nat) := (choices u none).find? (fun t => flag t == c)
def good (t : Code) :=
  let m := multiplicity t.1
  ((m == 1 && spot t == 0) ||
    (m == 5 && (hits t.1).length == 1 && weight (spot t) == 1)) &&
  (decide (flag t < 8) && back t.1 (flag t) == some t)

theorem table_law : quartets.all good = true := by decide +kernel

theorem mode_law (t : Code) (i : t∈quartets) :
    (multiplicity t.1 = 1 ∧ spot t = 0) ∨
    (multiplicity t.1 = 5 ∧ (hits t.1).length = 1 ∧ weight (spot t) = 1) := by
  have h := List.all_eq_true.mp table_law t i
  simp only [good,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc] at h
  exact h.1

theorem decode_law (t : Code) (i : t∈quartets) :
    flag t < 8 ∧ back t.1 (flag t) = some t := by
  have h := List.all_eq_true.mp table_law t i
  simp only [good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact h.2

-- Exactly two possible unordered quartets remain after seeing any member's row.
def localTest (t : Code) := (multiplicity t.1 == 1) ||
  (rows t).all (fun x => (choices t.1 (some x)).length == 2)
theorem local_table_law : quartets.all localTest = true := by decide +kernel

theorem local_law (t : Code) (i : t∈quartets) (m : multiplicity t.1 = 5)
    (x : Nat) (j : x∈rows t) : (choices t.1 (some x)).length = 2 := by
  have h := List.all_eq_true.mp local_table_law t i
  simp [localTest,m] at h
  exact h x j

-- A label tag is fixed before the pool is known. A receiver may still use the pool.
def Palette (s : Nat) := ∃ f : Nat → Nat,
   (∀ t, t∈quartets → f (spot t)<s) ∧
   (∀ t r, t∈quartets → r∈quartets → t.1=r.1 → f (spot t)=f (spot r) → t=r)

def clique := [1,2,4,16,64,128,512,1024]
def witnessPools := [447,831,955,958,1003,1006,1151,1530,1914,2033]
def offers (u a : Nat) := (choices u none).any (fun t => spot t == a)
def meet (a b : Nat) := witnessPools.any (fun u => offers u a && offers u b)

theorem clique_law : clique.Nodup ∧ clique.length=8 ∧
    clique.all (fun a => clique.all (meet a)) = true := by decide +kernel

theorem coexist_law (a b : Nat) (ia : a∈clique) (ib : b∈clique) :
    ∃ t r, t∈quartets ∧ r∈quartets ∧ t.1=r.1 ∧ spot t=a ∧ spot r=b := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp clique_law.2.2 a ia) b ib
  obtain ⟨u,_,p⟩ := List.any_eq_true.mp h
  obtain ⟨l,k⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨t,it,ht⟩ := List.any_eq_true.mp l
  obtain ⟨r,ir,hr⟩ := List.any_eq_true.mp k
  obtain ⟨i,x,_⟩ := (choices_law _ _ _).mp it
  obtain ⟨j,y,_⟩ := (choices_law _ _ _).mp ir
  exact ⟨t,r,i,j,x.trans y.symm,beq_iff_eq.mp ht,beq_iff_eq.mp hr⟩

theorem palette_law (s : Nat) : Palette s ↔ 8 ≤ s := by
  constructor
  · rintro ⟨f,bound,sep⟩
    rw [←clique_law.2.1]
    apply capacity_law _ clique_law.1 f s
    · intro a h
      obtain ⟨t,_,i,_,_,e,_⟩ := coexist_law a a h h
      exact e ▸ bound t i
    · intro a b h k eq
      obtain ⟨t,r,i,j,u,x,y⟩ := coexist_law a b h k
      rw [←x,←y] at eq ⊢
      exact congrArg spot (sep t r i j u eq)
  intro h
  refine ⟨paint,fun t i => Nat.lt_of_lt_of_le (decode_law t i).1 h,?_⟩
  intro t r i j u eq
  have e := (decode_law t i).2
  change flag t = flag r at eq
  rw [u,eq,(decode_law r j).2] at e
  exact (Option.some.inj e).symm
end StarLabels
