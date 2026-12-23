import ZeroRun
import MillionBits

namespace Window.Witness
open Window.Samples Window.K

set_option exponentiation.threshold 1200000

def root16 (i : ℕ) := climb 4 i 19
def visibleBits := 1048578
def prefixAt (i u : ℕ) := root16 i % 2^(u+1)

def record21 (i : ℕ) :=
  if i=0 then 2^317810 else
  if i=1 then 2^5 else
  if i=6 then 2^642368 else
  if i=9 then 2^179515 else 0

def record22 (i : ℕ) := if i=1 then 2^5 else 0

def Check (i : ℕ) :=
  alert (root16 i) visibleBits 21=record21 i ∧
  alert (root16 i) visibleBits 22=record22 i

instance (i : ℕ) : Decidable (Check i) := by unfold Check;infer_instance

end Window.Witness
