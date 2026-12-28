import ScalePlan

/- Keep the 1/512 exponent in the earlier question. The newer scale
   certificate is piecewise constant after dividing by k². -/
namespace Steps
set_option maxRecDepth 16384
set_option exponentiation.threshold 9000
variable {k n s c a : Nat}

def atCost (s : Nat) := 84*(s+8)
def scales (k n : Nat) := ∀ s, 2^atCost s≤k → (2^s*k)^2≤n
def passes (k n t : Nat) := t^512*k^1025<n^512
def protects (k t : Nat) := ∀ n, scales k n → passes k n t
def enough (k s t : Nat) := t^512*k<2^(1024*s)
def report (k : Nat) :=
  (2^924≤k ∧ 17^512*k<2^3072) ∨ 2^1008≤k

theorem bracket (lo : 2^atCost s≤k) :
    ∃ r, s≤r ∧ 2^atCost r≤k ∧ k<2^atCost (r+1) := by
  have pk := (Nat.two_pow_pos _).trans_le lo
  have q := (Nat.le_log2 pk.ne').mpr lo
  unfold atCost at *
  exact ⟨k.log2/84-8,by omega,(Nat.le_log2 pk.ne').mp (by omega),
    (Nat.log2_lt pk.ne').mp (by omega)⟩

theorem power_id (k s : Nat) : ((2^s*k)^2)^512=2^(1024*s)*k^1024 := by
  rw [←pow_mul,mul_pow,←pow_mul,mul_comm s]

theorem test (h : 0<k) (s t : Nat) :
    passes k ((2^s*k)^2) t ↔ enough k s t := by
  unfold passes enough
  rw [power_id,show k^1025=k*k^1024 from pow_succ' k 1024,←mul_assoc]
  exact mul_lt_mul_iff_of_pos_right (by positivity)

theorem admissible (less : k<2^atCost (s+1)) : scales k ((2^s*k)^2) := by
  intro j applied
  have u := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (applied.trans_lt less)
  unfold atCost at u
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (show j≤s by omega))) _

theorem succeeds {t : Nat} (openAt : 2^atCost s≤k) (fits : enough k s t) :
    protects k t := by
  intro n ok
  apply ((test ((Nat.two_pow_pos _).trans_le openAt) s t).mpr fits).trans_le
  exact Nat.pow_le_pow_left (ok _ openAt) _

theorem no_earlier (p : protects k 17) : 2^924≤k := by
  by_contra! low
  have e := p _ (admissible (s:=2) low)
  have pos : 0<k := by
    by_contra! q
    rw [show k=0 by omega] at e
    unfold passes at e
    simp at e
  have t := (test pos _ _).mp e
  unfold enough at t
  exact t.not_ge (le_trans (by decide +kernel : (2:Nat)^(1024*2)≤17^512)
    (Nat.le_mul_of_pos_right _ pos))

theorem forever (h : 2^1008≤k) : protects k 17 := by
  obtain ⟨r,large,ok,top⟩ := bracket (s:=4) h
  apply succeeds ok
  unfold enough
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left top (by positivity : 0<17^512))
  apply le_trans (Nat.mul_le_mul_right _ (by decide +kernel : 17^512≤(2:Nat)^2560))
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold atCost;omega)

theorem seventeen (k : Nat) : protects k 17 ↔ report k := by
  constructor
  · intro p
    by_cases high : 2^1008≤k
    · exact Or.inr high
    have low := no_earlier p
    have yes := p _ (admissible (s:=3) (by exact lt_of_not_ge high))
    exact Or.inl ⟨low,(test ((Nat.two_pow_pos _).trans_le low) 3 17).mp yes⟩
  · rintro (⟨h,g⟩ | big)
    · exact succeeds (s:=3) h g
    · exact forever big

theorem dyadic (e : Nat) :
    protects (2^e) 17 ↔ (924≤e ∧ e≤979) ∨ 1008≤e := by
  rw [seventeen,report,Nat.pow_le_pow_iff_right (by decide : 1<2),
    Nat.pow_le_pow_iff_right (by decide : 1<2)]
  have cut : 17^512*2^e<(2:Nat)^3072 ↔ e≤979 := by
    constructor
    · intro low
      by_contra! hi
      apply low.not_ge
      exact le_trans (by decide +kernel : (2:Nat)^3072≤17^512*2^980)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi))
    · intro small
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small))
        (by decide +kernel)
  rw [cut]

theorem first_permanent (e : Nat) :
    (∀ k, 2^e≤k → protects k 17) ↔ 1008≤e := by
  constructor
  · intro holds
    by_contra! lo
    have p := holds (2^1007) (Nat.pow_le_pow_right (by decide) (by omega : e≤1007))
    have q := (dyadic 1007).mp p
    omega
  · intro high k start
    exact forever ((Nat.pow_le_pow_right (by decide) high).trans start)

end Steps
