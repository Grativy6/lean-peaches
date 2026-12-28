import TwoWidths

/- Test both extensions directly. Only two positions in the given
   11-bit zero slice can send one extension to each new reading. -/
namespace TwoStarts
open Window.K Window.Warning Window.Warning.Lift Window.Cover Window.Census Finset

def lowAt (n : ℕ) := ways n 14 % 4096 = 0
def splits (n : ℕ) :=
  n<16384 ∧ ways n 14 % 2048=0 ∧ ¬(lowAt n ↔ lowAt (16384+n))

def singles := (rows 14 11 0).filter fun n => response (2^(14:ℕ).log2) n 14 % 2=1
def doubles (z : ℕ) := (range 16384).filter fun n =>
    ways n 14 % 4096 = z%4096 ∧ ways (16384+n) 14 % 4096 = z%4096

theorem direct (n : ℕ) : n ∈ singles ↔ splits n := by
  have h := account_one 14 11 0 n
  rw [singles,mem_filter,mem_rows]
  unfold splits Slice lowAt Nat.ModEq
  unfold yes at h
  change (if ways n 14 % 4096=0 then 1 else 0) +
    (if ways (16384+n) 14%4096=0 then 1 else 0) =
    (if ways n 14 % 2048=0 ∧ response (2^(14:ℕ).log2) n 14 % 2=1 then 1 else 0) +
    2*(if response (2^(14:ℕ).log2) n 14 % 2=0 ∧ ways n 14 %4096=0 then 1 else 0) at h
  change ((n<16384 ∧ 0=ways n 14%2048) ∧ response (2^(14:ℕ).log2) n 14%2=1) ↔ _
  split_ifs at h <;> omega

theorem twice (z : ℕ) : (doubles z).card = locked 14 11 z := by
  have same : doubles z =
      (range (2^((14:ℕ).log2+11))).filter fun n =>
      response (2^(14:ℕ).log2) n 14 % 2=0 ∧ ways n 14%2^(11+1)=z%2^(11+1) := by
    ext n
    rw [doubles,mem_filter,mem_filter]
    have h := account_one 14 11 z n
    unfold yes at h
    change (if ways n 14 % 4096=z%4096 then 1 else 0) +
      (if ways (16384+n) 14%4096=z%4096 then 1 else 0) =
      (if ways n 14 % 2048=z%2048 ∧ response (2^(14:ℕ).log2) n 14 % 2=1 then 1 else 0) +
      2*(if response (2^(14:ℕ).log2) n 14 % 2=0 ∧ ways n 14 %4096=z%4096 then 1 else 0) at h
    change (_ ∧ _) ↔ n ∈ range 16384 ∧ response (2^(14:ℕ).log2) n 14%2=0 ∧
      ways n 14 % 4096=z%4096
    apply and_congr_right
    intro _
    split_ifs at h <;> omega
  rw [same,locked]

theorem samples : splits 10248 ∧ splits 13319 := by
  have eq (n : ℕ) : ways n 14 = (along n 14).2 := by rw [along_exact]
  simp only [splits,lowAt,eq]
  decide +kernel

theorem addresses (n : ℕ) : splits n ↔ n=10248 ∨ n=13319 := by
  have small : singles.card=2 := allocation.1
  have both : ({10248,13319} : Finset ℕ) ⊆ singles := by
    intro i h
    rw [direct]
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact samples.1
    · exact samples.2
  have eq := Finset.eq_of_subset_of_card_le both (by rw [small];decide)
  rw [←direct,←eq]
  simp
end TwoStarts
