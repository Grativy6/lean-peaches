#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?use a fresh directory with the compiled meter proof modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Examples.lean <<'LEAN'
import TwoRowsSameView
open Window.Meters Window.K Window.Warning
set_option exponentiation.threshold 5000
example : Extra 4194303 1 := by
  rw [power_iff,one_count]
  exact ⟨by decide,22,by decide⟩
example : ¬Extra 4208191 1 := by
  rw [power_iff,one_count]
  rintro ⟨_,b,e⟩
  have h := congrArg Nat.log2 e
  rw [Nat.log2_two_pow,show Nat.log2 (4208191+1)=22 by decide +kernel] at h
  subst b
  revert e
  decide
example : 4194303 % (64*7*31) = 4208191 % (64*7*31) := by decide
example : ways 4194303 1/2^14=256 ∧ ways 4208191 1/2^14=256 := by
  rw [one_count,one_count]
  decide
example : (ways 4194303 1).log2=22 ∧ (ways 4208191 1).log2=22 := by
  rw [one_count,one_count]
  decide +kernel
example : ¬Extra row24 24 := full_match.2.2.2.2.2.2
LEAN
lean -j1 -DwarningAsError=true Examples.lean
echo "PASS six meter controls"
for name in Left Right Equal; do
  printf 'import TwoRowsSameView\nopen Window.Meters Window.K Window.Warning\nset_option exponentiation.threshold 5000\n' > "$name.lean"
done
echo 'example : ways row24 24/2^(4199-84)=2^84 := by rw [example24.2.2.1];decide' >>Left.lean
echo 'example : ways row24 24%2^43=0 := by rw [example24.2.2.2.2.1];decide' >>Right.lean
echo 'example : ways 4194303 1=ways 4208191 1 := by rw [one_count,one_count];decide' >>Equal.lean
for name in Left Right Equal;do
  if lean -j1 -DwarningAsError=true "$name.lean" >"$name.log" 2>&1;then echo "Unexpected acceptance $name";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$name.log" || { head -c 630 "$name.log";exit 1; }
  echo "Rejected $name";head -c 165 "$name.log";echo
done
