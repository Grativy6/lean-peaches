import FloorCharge
namespace Scales
open Window.K Window.Warning
set_option maxRecDepth 16384
set_option exponentiation.threshold 8192
set_option maxHeartbeats 4000000

def cost10 : Ten.I → ℕ := ![5,5,6,8,8,5,8,6,5,8]
def last10 : ℕ := 636325
def short10 : ℕ := 2057

theorem first10 : Crossing 10 20 2057 88 := by
  apply cross (by decide) _ (by decide)
  · exact count_at 3628800 (by decide) Ten.f decic (by decide +kernel)
  intro n late zeros
  have paid := scale (w:=8) decic (by decide) zeros
  have near := Ten.matches_seed n 9 (by decide) (by decide)
    (dvd_trans (pow_dvd_pow 2 (by decide : 17≤ 20+8)) paid)
  exact floor_of (d:=20) (w:=8) (m:=9) Ten.f Ten.der Ten.q
    Ten.seed cost10 Ten.diff Ten.tangent near (by decide +kernel) late paid

theorem end10 : Crossing 10 21 last10 171 := by
  apply cross (by decide) _ (by decide)
  · exact count_at 3628800 (by decide) Ten.f decic (by decide +kernel)
  intro n late zeros
  have paid := scale (w:=8) decic (by decide) zeros
  have near := Ten.matches_seed n 9 (by decide) (by decide)
    (dvd_trans (pow_dvd_pow 2 (by decide : 17≤ 21+8)) paid)
  exact floor_of (d:=21) (w:=8) (m:=9) Ten.f Ten.der Ten.q
    Ten.seed cost10 Ten.diff Ten.tangent near (by decide +kernel) late paid

theorem price10 (i : ℕ) : Gate 10 96 i ↔ 21 ≤ i := by
  have sample := count_at (b:=short10) (d:=20) (h:=88) 3628800 (by decide) Ten.f decic (by decide +kernel)
  exact price (n:=short10) (d:=20) end10 (by decide) (by decide)
    ⟨sample.1,sample.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by decide))⟩ i

def cost12 : Twelve.I → ℕ := ![7,7,9,8,8,8,9,8,8,8,7,7]
def last12 : ℕ := 579326328069
def short12 : ℕ := 13647823881

theorem first12 : Crossing 12 24 9743428 249 := by
  apply cross (by decide) _ (by decide)
  · exact count_at 479001600 (by decide) Twelve.f twelve_polynomial (by decide +kernel)
  intro n late zeros
  have paid := scale (w:=10) twelve_polynomial (by decide) zeros
  have near := Twelve.matches_seed n 10 (by decide) (by decide)
    (dvd_trans (pow_dvd_pow 2 (by decide : 19≤ 24+10)) paid)
  exact floor_of (d:=24) (w:=10) (m:=10) Twelve.f Twelve.der Twelve.q
    Twelve.seed cost12 Twelve.diff Twelve.tangent near (by decide +kernel) late paid

theorem end12 : Crossing 12 40 last12 440 := by
  apply cross (by decide) _ (by decide)
  · exact count_at 479001600 (by decide) Twelve.f twelve_polynomial (by decide +kernel)
  intro n late zeros
  have paid := scale (w:=10) twelve_polynomial (by decide) zeros
  have near := Twelve.matches_seed n 10 (by decide) (by decide)
    (dvd_trans (pow_dvd_pow 2 (by decide : 19≤ 40+10)) paid)
  exact floor_of (d:=40) (w:=10) (m:=10) Twelve.f Twelve.der Twelve.q
    Twelve.seed cost12 Twelve.diff Twelve.tangent near (by decide +kernel) late paid

theorem price12 (i : ℕ) : Gate 12 415 i ↔ 40 ≤ i := by
  have sample := count_at (b:=short12) (d:=39) (h:=375) 479001600 (by decide) Twelve.f twelve_polynomial (by decide +kernel)
  exact price (n:=short12) (d:=39) end12 (by decide) (by decide)
    ⟨sample.1,sample.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by decide))⟩ i

def cost14 : Fourteen.H → ℕ := ![9,9,10,12,10,8,9,12,9,8,9,11]
def last14 : ℕ := 563520833505906489548708583146209190032046288123721527394948220297938956050571601905713181
def short14 : ℕ := 54097123163778397883276728881378320606501526561130530850117686162265985091220355532439564

theorem first14 : Crossing 14 28 86323213 332 := by
  apply cross (by decide) _ (by decide)
  · exact count_at 87178291200 (by decide) Fourteen.f fourteen_polynomial (by decide +kernel)
  intro n late zeros
  have paid := scale (w:=11) fourteen_polynomial (by decide) zeros
  have near := Fourteen.matches_seed n 13 (by decide) seed700 (by decide +kernel) (by decide +kernel)
    (dvd_trans (pow_dvd_pow 2 (by decide : 25≤ 28+11)) paid)
  exact floor_of (d:=28) (w:=11) (m:=13) Fourteen.f Fourteen.der Fourteen.q
    seed700 cost14 Fourteen.diff (Fourteen.tangent 8192) near (by decide +kernel) late paid

theorem end14 : Crossing 14 300 last14 4137 := by
  apply cross (by decide) _ (by decide)
  · exact count_at 87178291200 (by decide) Fourteen.f fourteen_polynomial (by decide +kernel)
  intro n late zeros
  have paid := scale (w:=11) fourteen_polynomial (by decide) zeros
  have near := Fourteen.matches_seed n 13 (by decide) seed700 (by decide +kernel) (by decide +kernel)
    (dvd_trans (pow_dvd_pow 2 (by decide : 25≤ 300+11)) paid)
  exact floor_of (d:=300) (w:=11) (m:=13) Fourteen.f Fourteen.der Fourteen.q
    seed700 cost14 Fourteen.diff (Fourteen.tangent 8192) near (by decide +kernel) late paid

theorem price14 (i : ℕ) : Gate 14 4098 i ↔ 300 ≤ i := by
  have sample := count_at (b:=short14) (d:=299) (h:=4090) 87178291200 (by decide) Fourteen.f fourteen_polynomial (by decide +kernel)
  exact price (n:=short14) (d:=299) end14 (by decide) (by decide)
    ⟨sample.1,sample.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by decide))⟩ i

end Scales
