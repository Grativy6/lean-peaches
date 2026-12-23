import Certificate
namespace Window.Cover
open Finset Window.K Window.Warning

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

def sevenList : List End :=
  [(4,15),(6,23),(10,134),(10,410),(10,453),(11,836)]

def miss (a : End) := if a.1 = 4 then 7 else a.2 + 2^(a.1-1)

private theorem verify_seven (i : Fin 2048) : test 7 9 0 sevenList i.val = true := by
  revert i
  decide +kernel

theorem seven_atlas : atlas 7 9 0 = sevenList.toFinset :=
  check_list (w:=miss) (by decide) (by decide +kernel) verify_seven

theorem six_endings : (atlas 7 9 0).card = 6 ∧
    ∀ s, Exact (Slice 7 9 0) s → 6 ≤ s.card := by
  have c : (atlas 7 9 0).card = 6 := by
    rw [seven_atlas,List.toFinset_card_of_nodup (by decide +kernel : sevenList.Nodup)]
    rfl
  exact ⟨c,fun _ h => c ▸ atlas_least 7 9 0 h⟩

theorem seven_rows : (rows 7 9 0).card = 167 := by
  rw [area 7 9 0 (by decide),seven_atlas,mass,
    List.sum_toFinset _ (by decide +kernel : sevenList.Nodup)]
  decide +kernel

theorem eight_private (bits : ℕ) : Given 7 9 0 bits ↔ 8 ≤ bits := by
  rw [given_iff 7 8 0 bits (by decide),seven_rows]
  constructor
  · intro le
    by_contra! h
    have e := Nat.pow_le_pow_right (by decide : 0<2) (show bits≤7 by omega)
    omega
  · intro h
    exact le_trans (by decide : 167 ≤ 2^8) (Nat.pow_le_pow_right (by decide) h)

theorem no_private (b y : ℕ) (odd : y % 2 = 1) :
    (rows 7 (b+1) y).card = 1 ∧ Given 7 (b+1) y 0 := by
  have e := (odd_summary 7 b y (by decide) odd).1
  exact ⟨e,(odd_price 7 b y 0 (by decide) odd).mpr (by decide +kernel)⟩

theorem sixteen_endings (b y : ℕ) :
    (atlas 16 (b+1) y).card = 16 ∧
      ∀ s, Exact (Slice 16 (b+1) y) s → 16 ≤ s.card := by
  have e : (atlas 16 (b+1) y).card = 16 := power_exact 4 _ _
  exact ⟨e,fun s h => e ▸ atlas_least 16 _ _ h⟩

theorem read_again (n : ℕ) : 512 ∣ ways n 7 ↔
    n%16=15 ∨ n%64=23 ∨ n%1024=134 ∨ n%1024=410 ∨ n%1024=453 ∨ n%2048=836 := by
  rw [show 512 = (2:ℕ)^9 by decide,zero_ending 7 9 n (by decide),seven_atlas]
  simp only [List.mem_toFinset,sevenList,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_or_imp,exists_eq_left,Fits]
  rfl

end Window.Cover
