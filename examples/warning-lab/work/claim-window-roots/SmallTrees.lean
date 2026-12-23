import Certified
namespace Window.Roots
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem roots2 : Certificate 2 32 2 := by decide +kernel

theorem roots3 : Certificate 3 32 3 := by decide +kernel

theorem roots14 : Certificate 14 32 12 := by decide +kernel

theorem roots27 : Certificate 27 32 25 := by decide +kernel

theorem roots29 : Certificate 29 32 27 := by decide +kernel

theorem roots46 : Certificate 46 32 44 := by decide +kernel

-- Both k=3 and k=14 admit inconclusive shallow tests even though
-- at larger depth their exact counts are available.
theorem short_fail : probeBranches 3 4=none ∧ probeBranches 14 8=none ∧
    (Window.Rung.seeds 14 8).length=12 := by decide +kernel

theorem seventeen : Window.Census.forest 3 32 0=some 17 ∧ (places 3).card=3 :=
  ⟨by decide +kernel,roots3.equal (by decide)⟩

end Window.Roots
