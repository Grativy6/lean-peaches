import PrivateLabels

namespace Petals
open Layouts ThreeMarks PrivateLabels
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192



-- If one row is kept throughout, count the strict increases supplied by all the others.
def Other (k a : Nat) (xs : List Nat) :=
  ∀ ys, ys∈drops xs → view k (a::ys) ≠ view k (a::xs)

theorem swap_law (k a b : Nat) (xs : List Nat) :
    view k (a::b::xs)=view k (b::a::xs) := by
  unfold view
  rw [pool,pool,←Nat.or_assoc,Nat.or_comm a b,Nat.or_assoc]
  rfl

theorem anchored_law (k a : Nat) (xs : List Nat) (small : k<2048) (h : Other k a xs) :
    xs.length + weight (a &&& k) ≤ weight (view k (a::xs)) := by
  induction xs with
  | nil => simp [view,pool]
  | cons b xs ih =>
    have ht : Other k a xs := by
      intro ys i eq
      apply h (b::ys) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ys,i,rfl⟩))
      rw [swap_law,swap_law k a b xs]
      unfold view at *
      change (b ||| pool (a::ys)) &&& k = (b ||| pool (a::xs)) &&& k
      rw [Nat.and_or_distrib_right,Nat.and_or_distrib_right,eq]
    have add : weight (view k (a::xs)) < weight (view k (a::b::xs)) := by
      have d := h xs (by simp [drops])
      rw [swap_law] at d ⊢
      refine grow_law _ _ (Nat.lt_of_le_of_lt Nat.and_le_right small)
        (Nat.lt_of_le_of_lt Nat.and_le_right small) ?_ d
      change subset (pool (a::xs) &&& k) ((b ||| pool (a::xs)) &&& k)=true
      rw [Nat.and_or_distrib_right]
      exact right_law _ _
    have base := ih ht
    rw [List.length_cons]
    omega

theorem anchor_law (k a : Nat) (xs : List Nat) (small : k<2048) (h : Matters k xs) (i : a∈xs) :
    xs.length + weight (a &&& k) ≤ weight (view k xs)+1 := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rcases List.mem_cons.mp i with t|j
    · subst b
      have aux : Other k a xs := fun ys u => h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ys,u,rfl⟩))
      have p := anchored_law _ _ _ small aux
      rw [List.length_cons];omega
    have x := ih (tail_law _ _ _ h) j
    have g := step_law _ _ _ small h
    rw [List.length_cons];omega

theorem meet_law (p q : Nat) : subset (p &&& q) p=true := by
  unfold subset
  apply beq_iff_eq.mpr
  rw [Nat.and_comm (p &&& q),←Nat.and_assoc,Nat.and_self]

theorem restore_law (p q x y : Nat) (h : subset y p=true) (r : subset q y=true)
    (e : y &&& ((p ^^^ q) ||| x) = p &&& ((p ^^^ q) ||| x)) : y=p := by
  apply Nat.eq_of_testBit_eq
  intro i
  have l := bit_law _ _ i h
  have m := bit_law _ _ i r
  have t := congrArg (fun d => Nat.testBit d i) e
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at t
  cases hp : p.testBit i <;> cases hq : q.testBit i <;> cases hy : y.testBit i <;> simp_all

theorem contained_law (p q x : Nat) (h : subset q p=true)
    (t : p &&& ((p ^^^ q) ||| x) = p) : subset q x=true := by
  unfold subset
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  have l := bit_law _ _ i h
  have e := congrArg (fun d => Nat.testBit d i) t
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at e ⊢
  cases hp : p.testBit i <;> cases hq : q.testBit i <;> cases hx : x.testBit i <;> simp_all

theorem shared_law (xs : List Nat) (b : Bounded xs) (m : Matters (pool xs) xs)
    (d : Nat) (sizes : ∀ x, x∈xs → weight x=d) (cost : weight (pool xs)+1=xs.length+d)
    (q : Nat) (under : subset q (pool xs)=true) (stay : ∀ ys, ys∈drops xs → subset q (pool ys)=true) :
    ∀ x, x∈xs → subset q x=true := by
  intro x i
  let p := pool xs
  let k := (p ^^^ q) ||| x
  have sm := PrivateLabels.bounded_law _ b
  have sq : q<2048 := by
    have u := beq_iff_eq.mp under
    exact Nat.lt_of_le_of_lt (show q ≤ pool xs by exact u ▸ (Nat.and_le_right (n:=q) (m:=pool xs))) sm
  have sk : k<2048 := cap_law _ _ (Nat.xor_lt_two_pow (n:=11) sm sq) (b x i)
  have h : Matters k xs := by
    intro ys j eq
    have r := restore_law p q x (pool ys) (monotone_law _ _ (sub_law _ _ j)) (stay _ j) eq
    apply m _ j
    unfold view
    rw [r]
  have bound := anchor_law k x xs sk h i
  have z : x &&& k=x := beq_iff_eq.mp (right_law _ _)
  rw [z,sizes x i,←cost] at bound
  have full : view k xs=pool xs := by
    by_cases diff : view k xs=pool xs
    · exact diff
    have t := grow_law (view k xs) (pool xs) (Nat.lt_of_le_of_lt Nat.and_le_right sk) sm (meet_law _ _) diff
    omega
  exact contained_law _ _ _ under full
end Petals
