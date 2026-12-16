import FourColumns

namespace PrimeWorkshop.FiveColumns
open FourColumns

def ten := forced ++ [41]
def tailCode : ℕ := 191 * 193 * 197 * 199
def triple (g : ℕ) :=
  (g % 29 == 0 && g % 67 == 0) ||
  (g % tailCode == 0 && (g % 29 == 0 || g % 67 == 0))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 32000000 in
theorem checked : scan ten triple 5 0 = true := by decide +kernel

end PrimeWorkshop.FiveColumns
