#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with the compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import PeriodCases
open Window.Periods Window.K Window.Warning
example : period 42 17=42336 := at_42.1
example : period 17 17=289 := at_42.2.2.1
example : period 1 0=1 := by decide +kernel
example : period 0 4=0 := by decide +kernel
example : period 2 17=32 := by decide +kernel
example : EqualThrough 2 17 1 2 16 := first_at_17.1
example : ¬Run 2 17 1 1 17 := by rw [window,show period 2 17=32 by decide +kernel];decide
example : Tail 42 17 42336 100000000 := by rw [always_42]
example : ¬Tail 42 17 21168 100000000 := by rw [always_42];decide
example : voice 17 42336=42 := by decide +kernel
example : shared 47 17 42336=42 := by rw [block_gcd (by decide)];decide +kernel
example : Extra 23 3 ∧ ∀ s, shared s 3 24=4 := twenty_three
example : shared 77 13 28=1 := by rw [block_gcd (by decide)];decide
example : Readings 67 18 7=Readings 67 18 74 := by rw [same_trace];decide +kernel
LEAN
lean -s65536 -j1 -DwarningAsError=true Good.lean
echo "PASS 14 controls"
for n in Half One Tiny Same Odd Large;do
  cat > "$n.lean" <<'LEAN'
import PeriodCases
open Window.Periods Window.K Window.Warning
LEAN
done
echo 'example : Tail 42 17 21168 137 := by rw [always_42];decide' >> Half.lean
echo 'example : period 1 2=0 := by rw [(starts 1 2).2.1];decide' >> One.lean
echo 'example : period 17 17=17 := by rw [at_42.2.2.1];decide' >> Tiny.lean
echo 'example : Run 2 17 1 1 17 := by rw [window,show period 2 17=32 by decide +kernel];decide' >> Same.lean
echo 'example : shared 17 3 24=2 := by rw [twenty_three.2];decide' >> Odd.lean
echo 'example : shared 17 17 42336=84 := by rw [block_gcd (by decide), show voice 17 42336=42 by decide +kernel];decide' >> Large.lean
for n in Half One Tiny Same Odd Large;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
