import HighWord

/- Three bits specify an address class. On each such class the
   polynomial gains exactly twelve powers of two on every difference. -/
namespace Receipt
open ExtraRun Window.Turn
set_option maxHeartbeats 4000000

def constant : Fin 8 → ℤ := ![15347662848,18980978688,23456104448,28779921408,35135471616,42789060608,52069613568,63389319168]
def table : Fin 8 → Tape :=
  ![[0,382608,565031,-827400,1866256,-1928192,1247232,-425984,65536],
    [0,497525,396359,-150360,925456,-1125376,903168,-360448,65536],
    [0,595579,407839,168840,410256,-559104,616448,-294912,65536],
    [0,708081,500771,308280,186256,-186368,387072,-229376,65536],
    [0,849017,631475,385560,145936,35840,215040,-163840,65536],
    [0,1026178,791131,471240,208656,150528,100352,-98304,65536],
    [0,1247880,990659,602280,320656,200704,43008,-32768,65536],
    [0,1526534,1250639,795480,455056,229376,43008,32768,65536]]

theorem expand (r : Fin 8) (y : ℕ) :
    evaluateAt (r.val + 8*y) =
      constant r + 32768*y + 65536*value y (table r) := by
  fin_cases r <;> norm_num [evaluateAt,shift,eighth,value,constant,table] <;> ring

theorem compare {n m : ℕ} (small : n%8=m%8) (d : ℕ) :
    n ≡ m [MOD 2^(d+3)] ↔ evaluateAt n ≡ evaluateAt m [ZMOD (2:ℤ)^(d+15)] := by
  let r : Fin 8 := ⟨m%8,by omega⟩
  let u := n/8
  let v := m/8
  have en : n=r.val+8*u := by dsimp [r,u];omega
  have em : m=r.val+8*v := by dsimp [r,v];omega
  have row : n ≡ m [MOD 2^(d+3)] ↔ u ≡ v [MOD 2^d] := by
    rw [en,em,Nat.add_comm d 3,pow_add]
    constructor
    · intro same
      exact Nat.ModEq.mul_left_cancel' (by decide : 8≠0) (Nat.ModEq.add_left_cancel' _ same)
    · intro same
      exact (same.mul_left' (c:=8)).add_left _
  rw [row,Nat.modEq_iff_dvd,Int.modEq_iff_dvd,Int.natCast_pow,Nat.cast_ofNat]
  have eq : evaluateAt m-evaluateAt n =
      2^15 * (((v:ℤ)-u) * (1+2*slope v u (table r))) := by
    rw [en,em,expand,expand]
    have g := divided v u (table r)
    linear_combination 65536*g
  rw [eq,Nat.add_comm d 15,pow_add,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^15≠0)]
  have odd : ¬(2:ℤ) ∣ 1+2*slope v u (table r) := by omega
  exact ⟨fun dv => dvd_mul_of_dvd_left dv _,fun dv =>
    (Int.prime_two.coprime_iff_not_dvd.mpr odd).pow_left.dvd_of_dvd_mul_right dv⟩

def Enough (b : ℕ) :=
  ∀ n m : ℕ, n ≡ m [MOD 2^b] → ∀ d : ℕ,
    n ≡ m [MOD 2^(d+3)] ↔ evaluateAt n ≡ evaluateAt m [ZMOD (2:ℤ)^(d+15)]

theorem exact_price (b : ℕ) : Enough b ↔ 3≤b := by
  constructor
  · intro ok
    by_contra! lo
    have same := (show 0 ≡ 4 [MOD 2^2] by decide).of_dvd
      (Nat.pow_dvd_pow _ (by omega : b≤2))
    have bad := (ok 0 4 same 0).mpr (by decide +kernel)
    exact (by decide : ¬0 ≡ 4 [MOD 2^3]) bad
  · exact fun le _ _ same d => compare (same.of_dvd (Nat.pow_dvd_pow 2 le)) d

end Receipt
