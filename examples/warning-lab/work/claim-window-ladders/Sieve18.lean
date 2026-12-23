import CheckGroup0
import CheckGroup1
import CheckGroup2

namespace Window.Rung
open Window.K Window.Warning Window.Census Window.Samples
set_option exponentiation.threshold 1200000

theorem reviewed (s : Seed) (mem : s ∈ seeds 18 12) : Reviewed s := by
  rw [points] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch0
  · exact branch1
  · exact branch2
  · exact branch3
  · exact branch4
  · exact branch5
  · exact branch6
  · exact branch7
  · exact branch8
  · exact branch9
  · exact branch10
  · exact branch11
  · exact branch12
  · exact branch13
  · exact branch14
  · exact branch15
  · exact branch16
  · exact branch17

theorem named14 (s : Seed) (mem : s ∈ seeds 18 12) (id : s.r=14) :
    s=⟨14,1,2⟩ := by
  rw [points] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

theorem count_slots : (candidates 18 12 19).length=360 := eighteen_slots 19

theorem lone (n : ℕ) (mem : n ∈ candidates 18 12 19) :
    wants n = true ↔ n = 393230 := by
  constructor
  · intro h
    obtain ⟨s,hs,hj⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,small,e⟩ := List.mem_map.mp hj
    have good := reviewed s hs ⟨j,List.mem_range.mp small⟩
    have v := good.mp (e.symm ▸ h)
    have hj' : j=3 := v.2
    rw [←e,named14 _ hs v.1,hj']
    decide +kernel
  · rintro rfl
    decide +kernel

theorem real_slot : 393230 ∈ candidates 18 12 19 := by
  refine List.mem_flatMap.mpr ⟨⟨14,1,2⟩,?_,List.mem_map.mpr ⟨3,List.mem_range.mpr (by decide),?_⟩⟩
  · rw [points]
    decide +kernel
  · decide +kernel

theorem rows_again : (393230:ℕ) = 14+3*2^17 ∧ 393230%mask 17=17 ∧
    393230%mask 7=38 := by decide

theorem false_friend :
    ways 393230 18 % mask 17=1 ∧ ways 393230 18 % mask 7=18 ∧
    (ways 393230 18).trailingZeros=16 ∧
    2^282 < ways 393230 18 ∧ ways 393230 18 < 2^283 := by
  rw [←show (along 393230 18).2 = ways 393230 18 by rw [along_exact]]
  decide +kernel

theorem fails_seven : ¬ Extra 393230 18 := by
  intro h
  have z := passage (n:=393230) (k:=18) (t:=7) (x:=38)
    (by decide) (by decide +kernel) (by decide) h
  exact (by decide +kernel : gate 18 7 38 ≠ true) z

theorem fails_early : ¬ Extra 393230 18 := by
  intro h
  have d := halfway_divides 393230 18 h
  rw [←show (along 393230 18).2 = ways 393230 18 by rw [along_exact]] at d
  exact (by decide +kernel : ¬2^(2*18) ∣ (along 393230 18).2) d

theorem eighteen_million (n : ℕ) (lt : n < 2^1048578) : Extra n 18 ↔ n=37 := by
  constructor
  · intro h
    by_contra ne
    have mem := exposed n 19 lt h
    have eq := (lone n mem).mp (request n h ne)
    exact fails_seven (eq ▸ h)
  · rintro rfl
    exact halfway 18

end Window.Rung
