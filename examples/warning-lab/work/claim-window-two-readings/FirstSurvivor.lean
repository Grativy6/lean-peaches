import MillionBits
import Gate0
import Gate1
import Gate2
import Gate3

namespace Window.Samples
open Window.K Window.Warning
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1200000

def belt := (2:ℕ)^1048578
def end19 (i : ℕ) := climb 4 i 19
def joined (n : ℕ) := 2^1048574 ∣ ways n 16 ∧ gate 16 17 n = true
def survivor := end19 13 + belt*585

theorem all_pairs (i : ℕ) (lo : i < 16) : PairCheck i := by
  have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pc0
  · exact pc1
  · exact pc2
  · exact pc3
  · exact pc4
  · exact pc5
  · exact pc6
  · exact pc7
  · exact pc8
  · exact pc9
  · exact pc10
  · exact pc11
  · exact pc12
  · exact pc13
  · exact pc14
  · exact pc15

theorem short_ending (i : ℕ) (lo : i < 16) :
    end19 i ≡ short17 i [MOD mask 17] := by
  have t := (all_pairs i lo).1
  have lt : short17 i < mask 17 := t ▸ Nat.mod_lt _ (by decide : 0 < mask 17)
  exact Eq.trans t (Nat.mod_eq_of_lt lt).symm

theorem belt_mod : belt ≡ 2 [MOD mask 17] := by
  rw [Nat.ModEq,belt,wrap 17 1048578 (by decide)]
  decide

theorem gate_to_high (i h : ℕ) (lo : i < 16) :
    gate 16 17 (end19 i+belt*h) = pass17 i h := by
  have eq := (short_ending _ lo).add (belt_mod.mul_right h)
  unfold pass17 gate smallReading
  rw [show (end19 i + belt*h)%mask 17 = _ from eq]

theorem first_pass (i h : ℕ) (lo : i < 16) (small : h < 586) :
    gate 16 17 (end19 i+belt*h) = true ↔ i=13 ∧ h=585 := by
  rw [gate_to_high _ _ lo]
  exact (all_pairs i lo).2 ⟨h,small⟩

theorem end_size {i : ℕ} (lo : i < 16) : end19 i < belt := (climb_ok 4 i 19 lo).2.1

theorem joined_first : joined survivor := by
  refine ⟨?_,(first_pass 13 585 (by decide) (by decide)).mpr ⟨rfl,rfl⟩⟩
  have ok : end19 13 % 16 = 13 := (climb_ok 4 13 19 (by decide)).1
  have low : survivor % belt = end19 13 :=
    (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (end_size (by decide)))
  have i : survivor % 16 = 13 := by
    have d : 16 ∣ belt := Nat.pow_dvd_pow 2 (by decide : 4≤1048578)
    rw [←Nat.mod_mod_of_dvd survivor d,low,ok]
  apply (climb_iff 4 19 survivor).mpr
  change survivor%belt = end19 (survivor%16)
  rw [i,low]

theorem bracket : belt*585 ≤ survivor ∧ survivor < belt*586 := by
  have h := end_size (i:=13) (by decide)
  unfold survivor
  omega

theorem only_joint (n : ℕ) (h : joined n) (lt : n < belt*586) : n = survivor := by
  have e : n%belt = end19 (n%16) := (climb_iff 4 19 n).mp h.1
  have base : n=end19 (n%16)+belt*(n/belt) := by rw [←e,Nat.mod_add_div]
  have small : n/belt < 586 := by
    apply (Nat.div_lt_iff_lt_mul (by unfold belt;exact Nat.two_pow_pos _)).mpr
    rw [Nat.mul_comm]
    exact lt
  have check := (first_pass (n%16) (n/belt) (Nat.mod_lt _ (by decide)) small).mp
    (by rw [←base];exact h.2)
  rw [check.1,check.2] at base
  exact base

theorem earliest (n : ℕ) (h : joined n) : survivor ≤ n := by
  by_contra! lt
  exact lt.ne (only_joint n h (lt.trans bracket.2))

theorem second_meter : survivor % mask 17 = 101844 ∧
    ways survivor 16 % mask 17 = 2048 := by
  have h := (short_ending 13 (by decide)).add (belt_mod.mul_right 585)
  have e : survivor % mask 17 = 101844 := Eq.trans h (by decide +kernel)
  have small := smallReading_eq (k:=16) (t:=17) (x:=101844) (n:=survivor)
    (by decide +kernel) (Eq.trans e (by decide))
  exact ⟨e,small.symm.trans (by decide +kernel)⟩

theorem third_meter : survivor % mask 7 = 111 ∧ ways survivor 16 % mask 7 = 17 := by
  have e : survivor % mask 7 = 111 := by decide +kernel
  have small := smallReading_eq (k:=16) (t:=7) (x:=111) (n:=survivor)
    (by decide +kernel) (Eq.trans e (by decide))
  exact ⟨e,small.symm.trans (by decide +kernel)⟩

theorem counterfeit : ¬Extra survivor 16 := by
  intro h
  have p := passage (n:=survivor) (k:=16) (t:=7) (x:=111)
    (by decide) (by decide +kernel) (Eq.trans third_meter.1 (by decide)) h
  exact (by decide +kernel : gate 16 7 111 ≠ true) p

theorem beyond585 (n : ℕ) (hit : Extra n 16) (other : n ≠ 33) : belt*586 ≤ n := by
  have a := next16 n hit other
  have z : 2^1048574 ∣ ways n 16 := (climb_iff 4 19 n).mpr a.2
  have h : joined n := ⟨z,passage (t:=17) (by decide) (by decide +kernel) (Nat.ModEq.refl n) hit⟩
  by_contra! lt
  exact counterfeit ((only_joint n h lt) ▸ hit)

theorem final_interval (n : ℕ) (small : n < 2^1048578*586) :
    Extra n 16 ↔ n = 33 := by
  constructor
  · intro hit
    by_contra ne
    exact (Nat.not_le.mpr small) (beyond585 _ hit ne)
  · rintro rfl
    exact halfway 16

end Window.Samples
