import Sunflower

namespace PrivatePart
open Layouts ThreeMarks PrivateLabels Petals Sunflower 
set_option maxHeartbeats 36000000
set_option maxRecDepth 12288



-- Only the labels of a witness outside the common core can disappear.
def outside (w c : Nat) := w ^^^ (w &&& c)

theorem inside_law (w c : Nat) : subset (outside w c) w=true := by
  unfold subset
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [outside,Nat.testBit_and,Nat.testBit_xor]
  cases w.testBit i <;> cases c.testBit i <;> rfl

theorem split_law (w c : Nat) : c ||| outside w c = c ||| w ∧ c &&& outside w c = 0 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
  all_goals
    simp only [outside,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases w.testBit i <;> cases c.testBit i <;> rfl

theorem inherit_law (w c x y : Nat) (p : subset c x=true) (q : subset c y=true)
    (e : x &&& outside w c = y &&& outside w c) : x &&& w=y &&& w := by
  apply Nat.eq_of_testBit_eq
  intro i
  have a := bit_law _ _ i p
  have b := bit_law _ _ i q
  have k := congrArg (fun d => Nat.testBit d i) e
  simp only [outside,Nat.testBit_and,Nat.testBit_xor] at k ⊢
  cases hc : c.testBit i <;> cases hw : w.testBit i <;> cases hx : x.testBit i <;>
    cases hy : y.testBit i <;> simp_all

theorem stay_law (xs : List Nat) (many : 2 ≤ xs.length) (c : Nat)
    (common : ∀ x,x∈xs → subset c x=true) (ys : List Nat) (d : ys∈drops xs) :
    subset c (pool ys)=true := by
  have sub := PrivateLabels.sub_law xs ys d
  have nonempty : ys≠[] := by
    cases xs with
    | nil => simp at many
    | cons a rest =>
      rw [drops] at d
      rcases List.mem_cons.mp d with e|p
      · intro g;rw [←e,g] at many;simp at many
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp p
      simp
  cases ys with
  | nil => contradiction
  | cons t ts => exact trans_law (common t (sub t (by simp))) (left_law _ _)

theorem cover_law (xs : List Nat) (c w : Nat)
    (small : pool xs<2048) (many : 2≤xs.length)
    (cost : weight (pool xs)=xs.length+4) (size : weight c=4)
    (common : ∀ x,x∈xs → subset c x=true)
    (cw : subset c (pool xs)=true) (ww : subset w (pool xs)=true)
    (needed : Matters w xs) : c ||| w = pool xs := by
  have own := trans_law (inside_law w c) ww
  have privateOnly : Matters (outside w c) xs := by
    intro ys i e
    exact needed _ i (inherit_law w c _ _ (stay_law xs many c common ys i) cw e)
  have k := PrivateLabels.count_law _ _ (Nat.lt_of_le_of_lt (shrink_law _ _ own) small) privateOnly
  rw [full_law _ _ own] at k
  have t := cardinal_law c (outside w c)
  obtain ⟨u,v⟩ := PrivatePart.split_law w c
  rw [u,v,show weight 0=0 by decide,size] at t
  exact equal_law _ _ small (PrivateLabels.union_law _ _ _ cw ww) (by omega)
end PrivatePart
