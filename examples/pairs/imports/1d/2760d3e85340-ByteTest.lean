import Forever
namespace Six
open Window.K

theorem byte_init : (List.range 19).all (base 256) = true := by decide +kernel

/-- If a+256t can ever pass, the gcd of the step and the modulus
    must divide the initial count. Discard the clear cases first. -/
def check (a : ℕ) := decide (level (a%64)<6) || bytes.contains a ||
  count a 18 % Nat.gcd 256 (count (a+256) 18-count a 18) != 0

set_option maxHeartbeats 8000000 in
theorem checked : (List.range 256).all check=true := by decide +kernel

theorem last_extra : 128 ∣ ways 101 18 ∧ 128 ∣ slope 256 101 := by
  have H : 128 ∣ count 101 18 ∧ 128 ∣ count (101+256) 18-count 101 18 := by decide +kernel
  simpa only [counted,slope] using H

theorem different : bytes.Nodup ∧ bytes.length=18 ∧ 101 ∉ bytes := by decide +kernel

def consistent (a b : ℕ) :=
  decide (a=b) || decide (a%64 ≠ b%64) ||
    ((a==37 && b==165) || (a==165 && b==37))

theorem only : bytes.all (fun a => bytes.all (consistent a))=true := by decide +kernel
end Six
