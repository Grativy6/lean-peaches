import LanePolynomial

noncomputable section
namespace Stripes.Lanes
open Polynomial

variable {v q B n a i j d k : ℕ}

theorem two_slots (small : a<B) (tiny : d<B) (i : ℕ) :
    slot B (a+B*d) i=if i=0 then a else if i=1 then d else 0 := by
  cases i with
  | zero => rw [first_slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,ite_eq_left rfl]
  | succ i =>
    rw [next_slot,Nat.add_mul_div_left _ _ (by omega : 0<B),Nat.div_eq_of_lt small,zero_add]
    cases i with
    | zero => rw [first_slot,Nat.mod_eq_of_lt tiny];rfl
    | succ i => rw [next_slot,Nat.div_eq_of_lt tiny];simp [slot]

theorem holds_one (low : 1<B) (live : 1<2^v) (n : ℕ) :
    Holds B (2^v) n 1 1 := by
  have step (i : ℕ) : slot B 1 i=if i=0 then 1 else 0 := by
    simpa using two_slots low (show 0<B by omega) i
  constructor
  · intro i _
    rw [step];split <;> omega
  intro i _
  rw [step,coeff_one]
  split <;> simp

theorem holds_start (wide : v≤q) (cheap : 2^d<2^v) (a n : ℕ) :
    Holds (2^q) (2^v) n (((a%2^v)+2^q*2^d) &&& bits q v n) (onDisk a d (base 0)) := by
  have big := Nat.pow_le_pow_right (by decide : 0<2) wide
  have test := Nat.two_pow_pos d
  have high : 0<q := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,pow_zero] at big
    omega
  apply holds_mask high wide
  intro i _
  rw [two_slots ((Nat.mod_lt a (Nat.two_pow_pos v)).trans_le big) (cheap.trans_le big),
    base,onDisk,X_comp,coeff_add,coeff_C,coeff_C_mul,coeff_X]
  by_cases start : i=0
  · subst i;simpa using take_mod a (2^v)
  by_cases next : i=1
  · subst i;simp
  simp [start,next,Ne.symm next]

/-- Both packed polynomials carry the corresponding coefficients
    modulo 2^v through the truncated degree range. -/
theorem walk_ok (wide : q=2*v+2) (low : d<v) (price : i<a+2^v) (k n : ℕ) :
    let test := walk k a (2^d) (2^v) (2^q) (bits q v n) i
    Holds (2^q) (2^v) n test.1 (onDisk a d (segment k i)) ∧
    Holds (2^q) (2^v) n test.2.1 (onDisk a d (base i)) ∧ test.2.2=k.choose i := by
  dsimp only
  have tiny := Nat.pow_lt_pow_right (by decide : 1<2) low
  have live := Nat.two_pow_pos v
  have space : 3*2^v*2^v<2^q := by rw [wide];exact capacity v
  induction i with
  | zero =>
    rw [walk,segment,onDisk,one_comp,Nat.choose_zero_right]
    exact ⟨holds_one (Nat.one_lt_two_pow (by omega)) (Nat.one_lt_two_pow (by omega)) _,
      holds_start (by omega) tiny _ _,rfl⟩
  | succ i ih =>
    obtain ⟨hp,hb,number⟩ := ih (by omega)
    have move := change_ok (by omega : i+1≤a+2^v)
    have size : change a (i+1) (2^v)<2^v := Nat.mod_lt _ live
    have step : k.choose i*(k-i)/(i+1)=k.choose (i+1) := by
      rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]
    simp only [walk,number,step,segment_next,base_next,disk_add,disk_mul,
      pole_term,show onDisk a d (C (w k (i+1)))=C (w k (i+1)) by simp [onDisk]]
    refine ⟨holds_mask (by omega) (by omega) ?_,holds_mask (by omega) (by omega) ?_,trivial⟩
    · intro j lt
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        combine space size tiny (weight_small (i+1) (k.choose (i+1)) live)
          hp hb move (weight_ok k (i+1) live) j lt
    intro j lt
    have zero : ((↑(0:ℕ)):ℤ) ≡ 0 [ZMOD (↑(2^v:ℕ):ℤ)] := by simp
    simpa only [Nat.cast_pow,Nat.cast_ofNat,zero_mul,add_zero,map_zero] using
      combine space size tiny live hb hb move zero j lt

end Stripes.Lanes
