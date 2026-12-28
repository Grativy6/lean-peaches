import Both18Even
import Both18Odd
import Both20Even
import Both20Odd
import Inherited

namespace EarlySignal
open Window.K Window.Turn Window.Warning Window.EvenRoot Window.Samples
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000

variable {m j h i b c p q d l n x s e u : ℕ}

/-- If a positive string crosses the low boundary, dropping i places
    leaves a shorter string. The argument also covers i=0 and i=l. -/
theorem keep (low : 2^l∣x+1) (room : i≤l) : 2^(l-i) ∣ x/2^i+1 := by
  obtain ⟨t,ht⟩ := low
  rw [show l=i+(l-i) from (Nat.add_sub_of_le room).symm,pow_add,mul_assoc] at ht
  have pos := Nat.two_pow_pos i
  have upper : x/2^i < 2^(l-i)*t := by
    rw [Nat.div_lt_iff_lt_mul pos,mul_comm]
    omega
  have lower := Nat.lt_mul_div_succ x pos
  refine ⟨t,?_⟩
  have cap : x+1≤2^i*(x/2^i+1) := lower
  rw [ht] at cap
  have h := Nat.le_of_mul_le_mul_left cap pos
  omega

theorem outside {a : ℕ} (record : Report (word m j p) h a e) (light : h<l)
    (low : 2^l ∣ word m j s + 1) : p+l≤s+e := by
  by_cases before : s≤p
  · have eq := drop m j s (p-s)
    rw [Nat.add_sub_of_le before] at eq
    have := stretch (l:=l) record (p-s) (by rw [eq];exact low)
    omega
  · by_contra! cheaper
    have le : p≤s := by omega
    have eq := drop m j p (s-p)
    rw [Nat.add_sub_of_le le] at eq
    have remain := keep (i:=s-p) low (by omega)
    rw [eq] at remain
    have div := dvd_trans (Nat.pow_dvd_pow 2 (by omega : e+1≤l-(s-p))) remain
    have := record.2.2.symm.trans (Nat.mod_eq_zero_of_dvd div)
    exact (Nat.two_pow_pos e).ne' this

def Starts (m B : ℕ) :=
  Window.EvenRoot.size m 64 + 2*m ≤ (B:ℤ) ∧ above (2*m) B=[]

def Data (m c e : ℕ) :=
  ∀ j<2, ∃ h a, h<64+c ∧ Report (word m j (digits m 25)) h a e

def Safe (m c e q u : ℕ) :=
  ∀ s j : ℕ, j<2 → j+2*s+q < 2*m*u → s+e < digits m 25+c

theorem account {B : ℕ} (pos : 0<m) (start : Starts m B) (color : signBit m=true)
    (inherited : Depth m c) (later : Extra n (2*m)) (off : n≠2*(2*m)+1)
    (full : ways n (2*m)=2^(j+2*s)) :
    2^(64+c) ∣ word m j (s+64)+1 := by
  have large : B≤n := by
    by_contra! too
    have bad := ((from_half n _ _ too).mp later).resolve_left off
    rw [start.2] at bad
    contradiction
  have edge := floor_rule (d:=64) pos full
    (ready_at (start.1.trans (by exact_mod_cast large)))
  obtain ⟨z,hz⟩ := inherited n
  rw [color,Bool.toNat_true,Nat.cast_one,hz,split_word] at edge
  have paid : (2:ℤ)^(64+c) ∣ (word m j (s+64):ℤ)+1 := by
    rw [edge,pow_add,←mul_assoc];exact dvd_mul_right _ _
  exact_mod_cast paid

theorem more {B : ℕ} (pos : 0<m) (start : Starts m B) (color : signBit m=true)
    (inherited : Depth m c) (rows : Data m c e) (upper : 2^q<(2*m).factorial)
    (save : Safe m c e q u) (short : n.log2<u) :
    Extra n (2*m) ↔ n=2*(2*m)+1 := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ halfway _⟩
  by_contra off
  obtain ⟨live,b,power⟩ := (power_iff n (2*m)).mp h
  obtain ⟨j,s,tiny,eq⟩ : ∃ j s : ℕ, j<2 ∧ b=j+2*s := ⟨b%2,b/2,by omega,by omega⟩
  rw [eq] at power
  have cost := charge live.le upper power ((Nat.log2_lt (by omega : n≠0)).mp short)
  obtain ⟨h0,a,light,seen⟩ := rows j tiny
  have low := account pos start color inherited h off power
  have out := outside seen light low
  have := save s j tiny cost
  omega

theorem depthPrice (m c e q u : ℕ) :
    Safe m c e q u ↔ 2*m*u ≤ 2*(digits m 25+c-e)+q := by
  unfold Safe
  constructor
  · intro ok
    by_contra! debt
    have bad := ok (digits m 25+c-e) 0 (by decide) (by omega)
    omega
  · intro ok s j _ cap;omega

theorem inputs18 : Data 9 11 0 := by
  intro j small
  interval_cases j
  · exact ⟨_,_,by decide,reading18_0⟩
  · exact ⟨_,_,by decide,reading18_1⟩

theorem inputs20 : Data 10 27 1 := by
  intro j small
  interval_cases j
  · exact ⟨_,_,by decide,reading20_0⟩
  · exact ⟨_,_,by decide,reading20_1⟩

theorem low18 : Starts 9 (2^200) := by
  exact ⟨by push_cast;exact start18,early18⟩
theorem low20 : Starts 10 (2^216) := by
  exact ⟨by push_cast;exact start20,early20⟩

theorem cost18 (u : ℕ) : Safe 9 11 0 52 u ↔ u≤33554443 := by
  rw [depthPrice,digits];omega
theorem cost20 (u : ℕ) : Safe 10 27 1 61 u ↔ u≤33554444 := by
  rw [depthPrice,digits];omega

theorem hit18 (n : ℕ) (short : n.log2<33554443) : Extra n 18 ↔ n=37 :=
  more (by decide) low18 sign18 depth18 inputs18 (by decide : 2^52<(2*9).factorial)
    ((cost18 _).mpr le_rfl) short

theorem hit20 (n : ℕ) (short : n.log2<33554444) : Extra n 20 ↔ n=41 :=
  more (by decide) low20 sign20 depth20 inputs20 (by decide : 2^61<(2*10).factorial)
    ((cost20 _).mpr le_rfl) short

end EarlySignal
