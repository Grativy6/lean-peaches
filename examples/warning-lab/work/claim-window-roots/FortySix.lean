import Batch46_0
import Batch46_1
import Batch46_2
import Batch46_3
import Reassigned
namespace Window.Roots
open Window.K Window.Census Window.Warning Window.Rung Window.Samples Window.Slots Finset

theorem new_cost : budget 46=1552624 ∧ bound 46=102674 ∧ depth 46=101936 := by
  decide +kernel

theorem reduced_count : (places 46).card=44 := count46.equal (by decide)

theorem nonsquare46 : ¬ square 46 := by
  rw [count46.square_iff (by decide) (by decide)]
  decide

theorem length46 : (candidates 46 16 16).length=748 := by
  rw [slots,count46.2]

theorem pass46 (s : Seed) (mem : s∈seeds 46 16) : pass s = true := by
  have h : (seeds 46 16).all pass = true := by
    rw [entries46,List.all_append,List.all_append,List.all_append,batch0,batch1,batch2,batch3]
    rfl
  exact List.all_eq_true.mp h s mem

set_option exponentiation.threshold 150000

theorem finite46 (n : ℕ) (hi : n<2^131075) : Extra n 46 ↔ n=93 := by
  refine ⟨?_,fun e => e.symm ▸ halfway 46⟩
  intro hit
  have h := covers (J:=16) (by decide) census46 (by decide) hit hi
  obtain ⟨s,mem,hj⟩ := List.mem_flatMap.mp h
  obtain ⟨j,le,e⟩ := List.mem_map.mp hj
  have test := List.all_eq_true.mp (show (List.range 17).all (fun i =>
    allowed (lift 46 s i).r) = true from pass46 s mem) j le
  change allowed (lift 46 s j).r = true at test
  rw [e] at test
  have gateOk := passage (by decide : 2≤17) (by decide +kernel : freeOf (mask 17) 46)
    (Nat.ModEq.refl n) hit
  have := (power_iff _ _).mp hit
  simpa [allowed,gateOk,show ¬n≤46 by omega] using test

theorem total46 (s : Finset ℕ) (h : ∀ n∈s, Extra n 46) : s.card ≤ 45 := by
  apply whole_list (by decide : 16≤46) count46 _ s h
  intro n lt
  exact (finite46 n (lt.trans_le (Nat.pow_le_pow_right (by decide)
    (by decide +kernel : bound 46≤131075)))).mp

theorem row93 : Extra 93 46 := halfway 46

end Window.Roots
