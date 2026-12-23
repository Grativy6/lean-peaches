import FreshClass

namespace Stripes.Frequency
open Density Window.Settling

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

/-- The first predicted split beyond the old class table. -/
theorem class130 : testClass 204426449493796193377 72 130 72 137 268 269 268 :=
  by decide +kernel

theorem pair130 {k : ℕ} (rem : k%2^72=204426449493796193377) :
    Seed k 130 72 ∧ symbol k (130+2^72) 73=1 :=
  seed_from_test class130 rem (by decide) (by decide) (by decide)

theorem drop130 {k : ℕ} (rem : k%2^72=204426449493796193377) :
    loss (cleared k) 130 72=2 :=
  (paid_seed (pair130 rem).1 (pair130 rem).2).1

/-- Even allowance test. Both inputs and address are ordinary natural numbers. -/
def evenExample : ℕ := 23201595225803376319951859235636700827362

theorem class259 : testClass evenExample 135 259 136 265 524 525 524 :=
  by decide +kernel

theorem pair259 {k : ℕ} (rem : k%2^135=evenExample) :
    Seed k 259 136 ∧ symbol k (259+2^136) 137=1 :=
  seed_from_test class259 rem (by decide) (by decide) (by decide)

theorem drop259 {k : ℕ} (rem : k%2^135=evenExample) :
    loss (cleared k) 259 136=2 :=
  (paid_seed (pair259 rem).1 (pair259 rem).2).1

theorem even_exclusion {n t : ℕ} (large : evenExample < n) (addr : n%2^136=259) :
    Window.K.ways n evenExample ≠ 2^t := by
  have seed := pair259 (k:=evenExample) (by decide)
  exact no_power seed.1 seed.2 (by decide) (by decide) (by decide) large addr

/-- The sign-sensitive square fit uses x = 2*n - k + 3. -/
theorem centered_exclusion {n t : ℕ} (large : evenExample < n)
    (addr : (2*n-evenExample+3)%2^137=151022976637717116973295939769428623438631) :
    Window.K.ways n evenExample ≠ 2^t := by
  apply even_exclusion large
  unfold evenExample at *
  omega

end Stripes.Frequency
