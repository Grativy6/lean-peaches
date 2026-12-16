import All1274

namespace PrimeWorkshop.Second
open PrimeWorkshop.Growth
def candidate : ℕ → List ℕ
  | 0 => [7]
  | 1 => [7,13]
  | 2 => [7,317,13]
  | 3 => [7,317,67,13,19,2]
  | 4 => [7,1259,67,13,53,19,31,2]
  | 5 => [7,1259,67,127,13,181,53,19,31,2,41]
  | 6 => [7,1259,317,67,421,127,13,181,53,19,31,3,2,41,47]
  | _ => labels

def best (k : ℕ) := (candidate k).toFinset

set_option maxRecDepth 32000
set_option maxHeartbeats 32000000

theorem hit0 : serves 1274 0 (best 0) := by
  apply Second.works
  · unfold PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem hit1 : serves 1274 1 (best 1) := by
  apply Second.works
  · unfold PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem hit2 : serves 1274 2 (best 2) := by
  apply Second.works
  · unfold PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem hit3 : serves 1274 3 (best 3) := by
  apply Second.works
  · unfold PrimeRoutes.valid
    decide +kernel
  decide +kernel

#print axioms hit2
#print axioms hit3

end PrimeWorkshop.Second
