import Omissions

/-! What can be learned from a histogram of *the readings*? Multiplicity
matters. In particular, two missing readings can have the same residue. -/
namespace Seven
open Finset BinarySlices.Ticket

def counts (q m : ℕ) (i : Model) (r : ℕ) :=
  ∑ x ∈ row m i, if x % q = r then 1 else 0

def stamp (q m : ℕ) (i : Model) := (∑ x ∈ row m i, x^2) % q
def missing (m : ℕ) (i : Model) := left m i ^ 2 + right m i ^ 2

theorem aligned {m : ℕ} (hm : 2 ≤ m) (i j : Model) (q : ℕ)
    (same : left m i ≡ left m j [MOD q]) : right m i ≡ right m j [MOD q] := by
  apply same.add_left_cancel
  rw [(bounds hm i).2.2.2.2,(bounds hm j).2.2.2.2]

theorem crossed {m : ℕ} (hm : 2 ≤ m) (i j : Model) (q : ℕ)
    (same : left m i ≡ right m j [MOD q]) : right m i ≡ left m j [MOD q] := by
  apply same.add_left_cancel
  rw [add_comm (right m j),(bounds hm i).2.2.2.2,(bounds hm j).2.2.2.2]

theorem counts_iff {m : ℕ} (hm : 2 ≤ m) (i j : Model) (q : ℕ) :
    counts q m i = counts q m j ↔
    left m i % q = left m j % q ∨ left m i % q = right m j % q := by
  have compare (r : ℕ) := (balance hm i (fun x => if x % q = r then 1 else 0)).trans
    (balance hm j (fun x => if x % q = r then 1 else 0)).symm
  constructor
  · intro h
    by_contra! bad
    have e := congrFun h (left m i % q)
    unfold counts at e
    have b := compare (left m i % q)
    rw [e,ite_eq_left rfl,ite_eq_right (Ne.symm bad.1),ite_eq_right (Ne.symm bad.2)] at b
    omega
  intro h
  funext r
  unfold counts
  have b := compare r
  rcases h with a|a
  · have e : right m i % q = right m j % q := aligned hm i j q a
    rw [a,e] at b
    exact Nat.add_right_cancel b
  have e : right m i % q = left m j % q := crossed hm i j q a
  rw [a,e,add_comm (if right m j % q = r then 1 else 0)] at b
  exact Nat.add_right_cancel b

theorem stamp_iff {m : ℕ} (hm : 2 ≤ m) (i j : Model) (q : ℕ) :
    stamp q m i = stamp q m j ↔ missing m i ≡ missing m j [MOD q] := by
  have h : (∑ x ∈ row m i, x^2) + missing m i ≡
      (∑ x ∈ row m j, x^2) + missing m j [MOD q] := by
    unfold missing
    rw [balance hm i (fun x => x^2),balance hm j (fun x => x^2)]
  exact ⟨fun a => Nat.ModEq.add_left_cancel a h,fun a => Nat.ModEq.add_right_cancel a h⟩

theorem compress {m : ℕ} (hm : 2 ≤ m) {i j : Model} {q : ℕ}
    (h : counts q m i = counts q m j) : stamp q m i = stamp q m j := by
  rw [stamp_iff hm]
  unfold missing
  rcases (counts_iff hm i j q).mp h with a|a
  · exact (Nat.ModEq.pow 2 a).add ((aligned hm i j q a).pow 2)
  rw [add_comm (left m j ^ 2)]
  exact (Nat.ModEq.pow 2 a).add ((crossed hm i j q a).pow 2)

theorem odd_prime {m p : ℕ} (hm : 2 ≤ m) (hp : Nat.Prime p) (large : 2 < p)
    (i j : Model) : stamp p m i = stamp p m j ↔ counts p m i = counts p m j := by
  refine ⟨fun h => ?_,compress hm⟩
  rw [counts_iff hm]
  have sum : (left m i : ZMod p) + right m i = (left m j : ZMod p) + right m j := by
    rw [←Nat.cast_add,←Nat.cast_add,(bounds hm i).2.2.2.2,(bounds hm j).2.2.2.2]
  have sq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((stamp_iff hm i j p).mp h)
  unfold missing at sq
  push_cast at sq
  have zero : 2 * ((left m i : ZMod p) - left m j) * ((left m i : ZMod p) - right m j) = 0 := by
    rw [show (right m i : ZMod p) = left m j + (right m j : ZMod p) - left m i from
      eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact sum)] at sq
    linear_combination sq
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have ne : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod p) (n:=2),← Nat.cast_zero (R:=ZMod p),ne_eq,
      ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt large,Nat.zero_mod]
    decide
  rw [mul_assoc,mul_eq_zero,or_iff_right ne,mul_eq_zero,sub_eq_zero,sub_eq_zero,
    ZMod.natCast_eq_natCast_iff,ZMod.natCast_eq_natCast_iff] at zero
  exact zero
end Seven
