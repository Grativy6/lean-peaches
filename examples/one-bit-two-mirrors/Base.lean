import Residue

/-!
Two Broken Mirrors · The actual Ember record, checked by Lean.
Original data © 2026 Onur Eşer, CC BY 4.0
https://github.com/Hephaestus-Zero/schur-545/blob/main/anc/S6-545.txt
https://creativecommons.org/licenses/by/4.0/
Hearthline Wick reordered by 373 modulo 546 and recolored 64 sites.
Each three-bit field at position i stores the pile of i. Position zero is unused.
All closed computations in the proofs below use kernel reduction.
-/

namespace Mirrors
open MirrorResidue
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

abbrev Good (c : Nat → Nat) : Prop := SumFree 182 c

def Six (c : Nat → Nat) : Prop := ∀ i, 0 < i → i ≤ 545 → c i < 6

def Break (c : Nat → Nat) (i : Nat) : Prop :=
  0 < i ∧ i ≤ 272 ∧ c i ≠ c (546-i)

def AtMostOne (c : Nat → Nat) : Prop :=
  ∀ i j, Break c i → Break c j → i = j

def AtMostTwo (c : Nat → Nat) : Prop :=
  ∀ i j k, Break c i → Break c j → Break c k → i = j ∨ i = k ∨ j = k




def packed : Nat := 0xb142292123a5d2ea64052991886d750add2c1ad502c2cd02a352a2c8e0721840a51868663929753a0368ba2572b00d2a90d572b11c900551a850598c54aa21d2e8013298164ae560b49d2e97406ab48066d600a5542470b06c3480ac32311c8c0a9d44045980085940155aa0391c0e432a00d3290cc720551a007696024ea00566b35a4c8763b2515a2d002b3582aa543859142a5540491c0ec75306a3480ec760aca6c0ad566c8e1629851a01864623928a952a814b328153a4335ba1576981c86c4016ab359ae40922850c8
def entry (i : Nat) : Nat := (packed >>> (3*i)) &&& 7
def SameLow (c : Nat → Nat) : Prop := ∀ i, 0 < i → i ≤ 273 → c i = entry i
def pile : Nat → Nat
  | 0 => 0xa080030101020c0c04103010006040c080830282041c1804003030704081808303070606080c08107060e0010081c1020a06080818103000406041018182040406000828
  | 1 => 0x208048410400900a08001454410020029000010500880800209000404024a08000450510000829201010004820008088050400004a0020041151400082804801041090082
  | 2 => 0x170010800200200130000200020400042000a400d0024000c004c00280004000488008900010000a00190018001200580128002100010200020000640020020008400740
  | 3 => 0x1001248020864404000480009091909004920002402412049248908800900012420202021240004800884092490241201200024900484c484800090001011308200924004
  | 4 => 0x60004c8000010001a68082c0002400045c000800000320000000003410165800088000d340416000000000260000008001d1000120001a080b2c000400000990003000
  | 5 => 0x40092020349092124a0008202480921212004901212004901242030900242000900000480021200486021240494024240490024242480920208002924248496020248010
  | _ => 0
def locked : Nat := 0x3b6bffef9bdfffdbff7f6ded6dfdff67fdeb7fedffbdbdfe5ffdeb6ffd6dfba5ffdedbdffd2efdb5fff6bfffd7fdefeffdbff6bdff77fffdb5bfb7f7fedfffdeefbffeb6e

/-- For each x verify its pile membership, and disjointness with that
same pile shifted by x. All possible positive y are checked at once. -/
def localTest (i : Nat) : Bool :=
  (entry i < 6) && (pile (entry i)).testBit i &&
  (((pile (entry i) >>> i) &&& pile (entry i)) == 0)

theorem localChecks : ∀ i, 0 < i → i ≤ 545 → localTest i = true := by
  have h : (List.range 545).all (fun t => localTest (t+1)) = true := by decide +kernel
  intro i hi hle
  obtain _ | t := i
  · omega
  exact List.all_eq_true.mp h t (List.mem_range.mpr (by omega))

theorem member {i : Nat} (hi : 0 < i) (hle : i ≤ 545) :
    entry i < 6 ∧ (pile (entry i)).testBit i = true ∧
      ((pile (entry i) >>> i) &&& pile (entry i)) = 0 := by
  have h := localChecks i hi hle
  simp only [localTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem six_entry : Six entry := fun _ hi hj => (member hi hj).1

theorem valid_entry : Good entry := by
  intro x y hx hy hz he eq
  have hzero := (member hx (by omega)).2.2
  have b := (member hy (by omega)).2.1
  have d := (member (i:=x+y) (by omega) (by omega)).2.1
  rw [← he] at b
  rw [← eq] at d
  have hb := congrArg (fun q : Nat => q.testBit y) hzero
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,d,b,Nat.zero_testBit] at hb
  contradiction

theorem exact_breaks (i : Nat) : Break entry i ↔ i = 182 ∨ i = 207 := by
  have h : (List.range 273).all (fun j =>
      (entry j != entry (546-j)) == (j == 182 || j == 207)) = true := by decide +kernel
  by_cases hi : i = 0
  · subst i
    simp [Break]
  by_cases hle : i ≤ 272
  · have hz := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at hz
    have hq := congrArg (fun b : Bool => b = true) hz
    simp [Bool.or_eq_true] at hq
    unfold Break
    exact ⟨fun t => hq.mp t.2.2,fun t => ⟨by omega,hle,hq.mpr t⟩⟩
  · unfold Break
    omega

theorem two_suffice : AtMostTwo entry := by
  intro i j k
  rw [exact_breaks, exact_breaks, exact_breaks]
  omega

theorem forced {c : Nat → Nat} (h : Good c) : Break c 182 :=
  ⟨by decide, by decide,h 182 182 (by decide) (by decide) (by decide) rfl⟩

theorem three_sites {c : Nat → Nat} (h : Good c)
    (h1 : c 25 = c 207) (h2 : c 25 = c 364) : Break c 207 := by
  refine ⟨by decide, by decide, ?_⟩
  intro h3
  exact h 25 339 (by decide) (by decide) (by decide) (h1.trans h3) h2

theorem two_forced_by_three {c : Nat → Nat} (h : Good c)
    (h1 : c 25 = c 207) (h2 : c 25 = c 364) : ¬ AtMostOne c := by
  intro ho
  have := ho _ _ (forced h) (three_sites h h1 h2)
  omega

end Mirrors
