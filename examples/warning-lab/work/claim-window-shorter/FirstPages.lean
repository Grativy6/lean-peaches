import OnePerRoot
import ShortList
import HighGate
import Certified

namespace Window.Shorter
open Window.Rung Window.Samples Window.Census Window.Roots Window.Warning Finset

def permitted (k n : ℕ) := decide (n≤k) || n == 2*k+1 || !(gate k 17 n && gate k 19 n && gate k 13 n)
def line (k : ℕ) (s : Seed) := (List.range 15).all (fun j => permitted k (lift k s j).r)
def page (k : ℕ) := (seeds k 32).all (line k)
def total (k : ℕ) := if k=46 then 44 else k

structure Panel (k : ℕ) : Prop where
  count : Certificate k 32 (total k)
  checked : page k = true

variable {k n : ℕ}

theorem free_three (small : k≤64) : freeOf (mask 17) k ∧ freeOf (mask 19) k ∧ freeOf (mask 13) k := by
  have one : freeOf (mask 17) 64 := by decide +kernel
  have two : freeOf (mask 19) 64 := by decide +kernel
  have three : freeOf (mask 13) 64 := by decide +kernel
  exact ⟨fun i => one ⟨i.val,lt_of_lt_of_le i.isLt small⟩,
    fun i => two ⟨i.val,lt_of_lt_of_le i.isLt small⟩,
    fun i => three ⟨i.val,lt_of_lt_of_le i.isLt small⟩⟩

theorem earlier (hk : 16≤k) (small : k≤64) (p : Panel k)
    (limit : n<2^(k.log2+precision 14)) : Extra n k ↔ n=2*k+1 := by
  refine ⟨?_,fun e => e.symm ▸ halfway k⟩
  intro hit
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp p.count.1
  have u := covers (J:=14) (by omega : 2≤k) ok (by omega) hit limit
  obtain ⟨s,m,h⟩ := List.mem_flatMap.mp u
  obtain ⟨j,l,e⟩ := List.mem_map.mp h
  have row := List.all_eq_true.mp p.checked s m
  have entry := List.all_eq_true.mp row j l
  change permitted k (lift k s j).r = true at entry
  rw [e] at entry
  obtain ⟨a,b,c⟩ := free_three small
  have mask1 := passage (by decide : 2≤17) a (Nat.ModEq.refl _) hit
  have mask2 := passage (by decide : 2≤19) b (Nat.ModEq.refl _) hit
  have mask3 := passage (by decide : 2≤13) c (Nat.ModEq.refl _) hit
  have gt := (power_iff _ _).mp hit
  simpa [permitted,mask1,mask2,mask3,show ¬ n≤k by omega] using entry

theorem enough_height (small : k≤64) : start k≤k.log2+precision 14 := by
  have a : k.log2≤6 := by
    rcases k.eq_zero_or_pos with h|p
    · rw [h];decide
    · exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
        ((Nat.log2_self_le p.ne').trans_lt (by omega : k < 2^(6+1))))
  have le := Nat.mul_le_mul (show 48*k.log2+128≤416 by omega) small
  rw [show precision 14=32766 by decide]
  unfold start
  omega

theorem later (hk : 16≤k) (small : k≤64) (p : Panel k)
    (hit : Extra n k) (apart : n≠2*k+1) : rare k n := by
  apply hit_is_rare hk _ hit
  have := (power_iff _ _).mp hit
  apply (enough_height small).trans
  exact (Nat.le_log2 (by omega : n≠0)).mpr (le_of_not_gt fun h => apart
    ((earlier hk small p h).mp hit))

theorem all_hits_bound (hk : 16≤k) (small : k≤64) (p : Panel k) (s : Finset ℕ)
    (hs : ∀ n∈s, Extra n k) : s.card≤total k+1 := by
  have tail := bounded hk (s.erase (2*k+1)) (fun n hn =>
    later hk small p (hs n (mem_erase.mp hn).2) (mem_erase.mp hn).1)
  rw [p.count.equal (by omega)] at tail
  by_cases mem : 2*k+1∈s
  · rw [card_erase_of_mem mem] at tail
    omega
  · rw [erase_eq_of_notMem mem] at tail
    omega

end Window.Shorter
