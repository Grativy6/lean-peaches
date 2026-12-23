import NextEven
namespace Window.Slots
open Window.Samples Window.Census Window.Warning Window.Rung

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
set_option exponentiation.threshold 270000 in
theorem twenty_deep : (candidates 20 10 17).all (rejected 20) := by decide +kernel

set_option exponentiation.threshold 270000 in
theorem twenty_prefix (n : ℕ) (hi : n<2^262146) : Extra n 20 ↔ n=41 :=
  front (by decide) twenty_tree (by decide) (by decide +kernel)
    (by decide +kernel) twenty_deep n hi

end Window.Slots
