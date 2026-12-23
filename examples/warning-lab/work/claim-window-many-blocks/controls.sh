#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with the compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import ManyAudit
open Window.High Window.Many Window.OddSurvey Window.K Window.Warning
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
example : size 3 17 1=137 := rfl
example : span 3 0=16 := rfl
example : safeThrough 3 0 1 16 := (sharp_sixteen _).mpr (by decide)
example : ¬safeThrough 3 0 1 17 := by rw [sharp_sixteen];decide
example : delayed 3 0 17 1 4 1 (depthAt 17 1) := (delayed137 1 (by decide) (by decide)).mpr (.inl rfl)
example : delayed 3 0 17 1 4 17 (depthAt 17 17) := (delayed137 17 (by decide) (by decide)).mpr (.inr rfl)
example : ¬delayed 3 0 17 1 4 3 (depthAt 17 3) := by rw [delayed137 3 (by decide) (by decide)];decide
example : groups 16=8 := rfl
example : proposed.length=137 := by decide +kernel
example : proposed.Nodup := checked.2.1
example : Nat.factorial 137%2^135=2^134 := by decide +kernel
example : ¬2^136 ∣ price proposed 275 := by decide +kernel
example : 275 ∈ proposed := by decide +kernel
example : clears 275 137 (2^274) := by decide +kernel
example : ¬clears 275 137 (2^275) := by decide +kernel
example : Extra 275 137 := (one_hundred_thirty_seven _).mpr rfl
example : ¬Extra 137 137 := by rw [one_hundred_thirty_seven];decide
example : rows91.length=89 ∧ rows123.length=121 := by decide +kernel
example : Extra 183 91 := (only_91 _).mpr rfl
example : Extra 247 123 := (only_123 _).mpr rfl
example : ¬Extra 247 91 := by rw [only_91];decide
example : ¬Extra 183 123 := by rw [only_123];decide
example : Extra 23 3 := (three_iff 23).mpr (.inr rfl)
example : Extra 7 3 := (three_iff 7).mpr (.inl rfl)
example : Extra 15 1 := (one_iff 15).mpr ⟨4,by decide,rfl⟩
example : ¬Extra 1 1 := by rw [power_iff];simp
example : Extra 11 5 := (odd_high 5 11 (by decide) (by decide) (by decide)).mpr rfl
example : ∀ n, Extra n 129 ↔ n=259 := fun n => odd_high 129 n (by decide) (by decide) (by decide)
example : ∀ n, Extra n 137 ↔ n=275 := one_hundred_thirty_seven
example : ∀ n, ¬2^17 ∣ model 23797942 26587136 n := no_square_91
example : ∀ n, ¬2^17 ∣ model 30838518 9322496 n := no_square_123
LEAN
lean -s65536 -j1 -DwarningAsError=true Good.lean
echo "PASS 31 controls"
for n in Past Before Bill Count Miss Two Wrong Earlier Flip New Late Drop;do
  cat > "$n.lean" <<'LEAN'
import ManyAudit
open Window.High Window.Many Window.OddSurvey Window.K Window.Warning
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
LEAN
done
echo 'example : safeThrough 3 0 1 17 := by rw [sharp_sixteen];decide' >> Past.lean
echo 'example : ¬safeThrough 3 0 1 16 := by rw [sharp_sixteen];decide' >> Before.lean
echo 'example : 2^135∣Nat.factorial 137 := by decide' >> Bill.lean
echo 'example : proposed.length=136 := by decide' >> Count.lean
echo 'example : rows91.length=91 := by decide' >> Miss.lean
echo 'example : rows123.length=123 := by decide' >> Two.lean
echo 'example : Extra 274 137 := by rw [one_hundred_thirty_seven];decide' >> Wrong.lean
echo 'example : Extra 129 65 := by rw [only_65];decide' >> Earlier.lean
echo 'example : 2^17∣model 30838518 9322496 17 := by decide' >> Flip.lean
echo 'example : clears 275 137 (2^275) := by decide' >> New.lean
echo 'example : Extra 275 91 := by rw [only_91];decide' >> Late.lean
echo 'example : ¬delayed 3 0 17 1 4 17 (depthAt 17 17) := by rw [delayed137 17 (by decide) (by decide)];decide' >> Drop.lean
for n in Past Before Bill Count Miss Two Wrong Earlier Flip New Late Drop;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
