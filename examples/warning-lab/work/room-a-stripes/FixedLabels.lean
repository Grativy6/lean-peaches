import FixedList

noncomputable section
namespace Stripes.Fixed
open Center Slide Seven SquareTest Expansion
open Window.K (ways)

variable {a i m b w W t d j u l n x z S : ℕ}

def liftBlock (i w : ℕ) := 2^(2*i-i.log2)*w

theorem ways_size (left : b≤1) (old : 4 ≤ i) : ways i b < 2^i := by
  have bound := ratio old
  have := size_zero_one (i:=i) left
  omega

theorem shape_start (side : b≤1) (index : 4 ≤ i) (pos : 0 < W) :
    let p := packet b i (ways i b) W
    p.const = 0 ∧ p.linear = 0 ∧ 0 < p.a := by
  have link : (ways i b:ℤ) = 1+(b:ℤ)*i := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · simp [start_zero]
    · simp [start_one,add_comm]
  dsimp only [packet]
  rw [link]
  exact first_layer side (by omega) (by exact_mod_cast pos)

theorem decompose (tr : Trace m 2 b t a i j u)
    (high : i ≤ m) (old : 4 ≤ i) (form : t=2^(m-i.log2)*w+u) :
    ∃ x : ℕ, a-i=2^i*2^(m-i)*x ∧
      2^m*t=ways i b*2^(m-i)*x+liftBlock i w*(2^(m-i))^2 ∧
      x ≤ liftBlock i w*2^(m-i) := by
  have less := tr.inside.trans_lt tr.away
  have gap := tr.gap
  rw [← Nat.cast_sub less.le] at gap
  have div : 2^m ∣ a-i := by exact_mod_cast gap
  obtain ⟨x,eq⟩ := div
  have link : 2^i*2^(m-i)=2^m := by rw [← pow_add,Nat.add_sub_of_le high]
  have value : ways i b*2^(m-i)*x=2^m*u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i)
    calc
      _ = ways i b*(2^i*2^(m-i)*x) := by ring
      _ = ways i b*(a-i) := by rw [link,eq]
      _ = _ := by rw [tr.address,pow_add];ring
  have size : i.log2 ≤ i := Nat.lt_two_pow_self.le.trans
    (Nat.log2_self_le (by have := tr.new;omega))
  have eqN : 2^m*t=ways i b*2^(m-i)*x+liftBlock i w*(2^(m-i))^2 := by
    rw [form,mul_add,← mul_assoc,← pow_add,value,liftBlock,add_comm (2^m*u),mul_right_comm,
      ← pow_mul,← pow_add,show 2*i-i.log2+(m-i)*2=m+(m-i.log2) by omega]
  refine ⟨x,by rw [link,eq],eqN,?_⟩
  have lim : a-i < 2^m*t := by
    have top := tr.top
    unfold row at top
    have := tr.new
    omega
  have strict := ways_size tr.small old
  have low := Nat.mul_le_mul_right (2^(m-i)*x) (show ways i b+1 ≤ 2^i from strict)
  have big : (ways i b+1)*(2^(m-i)*x) < ways i b*2^(m-i)*x+liftBlock i w*(2^(m-i))^2 := by
    apply low.trans_lt
    rw [← mul_assoc,link,← eq,← eqN]
    exact lim
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (m-i))
  rw [add_mul,one_mul,← mul_assoc] at big
  convert (Nat.le_of_lt (Nat.lt_of_add_lt_add_left big)) using 1
  ring

theorem block_multiple (high : i ≤ m) (w : ℕ) : 2^m ∣ liftBlock i w*(2^(m-i))^2 := by
  have size : i.log2 ≤ i := by
    by_cases eq : i=0
    · subst i;decide
    exact Nat.lt_two_pow_self.le.trans (Nat.log2_self_le eq)
  rw [liftBlock,mul_right_comm,← pow_mul,← pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem give_source (late : 28 ≤ m) (side : b ≤ 1) (fit : t ≤ 2^(m-1))
    (tr : Trace m 2 b t a i j u) (high : i ≤ m) (old : 4 ≤ d)
    (seed : Frequency.Seed (row b m t) a d)
    (off : a-i=2^i*2^(m-i)*x)
    (eqN : 2^m*t=ways i b*2^(m-i)*x+liftBlock i w*(2^(m-i))^2) :
    ∃ q : Source b i (ways i b) m,
      q.z = 2^i*2^(m-i)*x ∧ q.Y = liftBlock i w*(2^(m-i))^2 := by
  have less := tr.inside.trans_lt tr.away
  have addr : 2^m ∣ a-i := by
    have gap := tr.gap
    rw [← Nat.cast_sub less.le] at gap
    exact_mod_cast gap
  have cap : row b m t ≤ 2^(2*m) := by
    have lim := Nat.mul_le_mul_left (2^m) fit
    rw [← pow_add,show m+(m-1)=2*m-1 by omega] at lim
    have pow := Nat.two_pow_pos (2*m-1)
    have eq : 2^(2*m)=2^(2*m-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    unfold row
    omega
  refine ⟨⟨row b m t,a-i,liftBlock i w*(2^(m-i))^2,d,old,?_,Nat.le_of_dvd (by omega) addr,
    cap,addr,block_multiple high w,?_⟩,off,rfl⟩
  · rwa [Nat.add_sub_of_le less.le]
  rw [row,eqN,off]
  ring

end Stripes.Fixed
