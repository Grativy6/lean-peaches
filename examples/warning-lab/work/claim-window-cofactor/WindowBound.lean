import Landings
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

theorem envelope (hn : 2≤n) (hk : 2≤k) : ways n k ≤ n^k := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [show (2:ℕ)=1+1 from rfl,increment,one_count,Window.Center.standard_choose,
      Nat.choose_two_right]
    have a := Nat.div_mul_le_self (n*(n-1)) 2
    have f : n*(n-1)+n=n*n := by rw [←Nat.mul_succ,show (n-1).succ=n by omega]
    change n+1+n*(n-1)/2≤n^2
    nlinarith [Nat.mul_le_mul_left n hn]
  | succ k hk ih =>
    have a : choose n k≤ways n k := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      rw [increment];exact Nat.le_add_left ..
    have step : 2*choose n (k+1)≤n*choose n k := by
      nlinarith [adjacent n k,Nat.mul_le_mul_right (choose n (k+1)) hk]
    rw [increment,pow_succ]
    nlinarith [Nat.mul_le_mul_left n a,Nat.mul_le_mul_left n ih,
      Nat.mul_le_mul_right (ways n k) hn]

def Far (k a p : ℕ) :=
  k<p ∧ cap k a+1<p ∧ ways (edge k a) k<p

theorem cheaper (ha : 0<a) :
    ways (edge 16 a) 16 ≤ (cap 16 a)^8 := by
  have f : 2≤edge 16 a := by
    apply Nat.le_sqrt.mpr
    rw [cap,constants.1]
    exact le_trans (by decide : 2*2≤720720) (Nat.le_mul_of_pos_right _ (rest_pos ha))
  apply (envelope f (by decide)).trans
  have u : edge 16 a * edge 16 a ≤ cap 16 a := Nat.le_sqrt.mp (le_refl _)
  rw [show (16:ℕ)=2*8 from rfl,pow_mul,pow_two]
  exact Nat.pow_le_pow_left u _

theorem convenient (ha : 0<a) (huge : 2^(8*(a+20)) ≤ p) : Far 16 a p := by
  have pos := rest_pos ha
  have lower : 16≤cap 16 a := by
    rw [cap,constants.1]
    exact le_trans (by decide : 16≤720720) (Nat.le_mul_of_pos_right _ pos)
  have high : cap 16 a < 2^(a+20) := by
    rw [cap,constants.1,pow_add,mul_comm 720720]
    have w := Nat.two_pow_pos a
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.sub_le _ _) (by decide) w
  have strong : cap 16 a ^ 8 < p := by
    rw [mul_comm 8,pow_mul] at huge
    exact (Nat.pow_lt_pow_left high (by decide : 8≠0)).trans_le huge
  have squeeze : cap 16 a + 1 ≤ cap 16 a ^ 8 := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0<cap 16 a) (by decide : 2≤8))
    nlinarith
  exact ⟨by omega,by omega,(cheaper ha).trans_lt strong⟩

theorem force (hp : p.Prime) (ha : 0<a) (big : Far (2*m) a p)
    (eq : ways n (2*m)=2^(a*p^e)) :
    ∃ c, Pair n (2*m) a p e c (c+1) ∧ Land (2*m) a c := by
  obtain ⟨c,d,s⟩ := pair_of eq
  have f := s.past hp big.1 ha big.2.1 big.2.2 eq
  rw [s.equal hp ha big.2.1] at s
  exact ⟨c,s,f⟩

theorem far_read (hp : p.Prime) (big : Far 16 a p) (ha : 0<a)
    (lt : 16<n) (late : n≠33) (eq : ways n 16=2^(a*p^e)) :
    ∃ c, Land 16 a c ∧ stamp (n%16) (n%6435) c ∧
      n ≡ c [MOD p] ∧ n%16∈stages (a%2) (n%6435) := by
  obtain ⟨c,s,w⟩ := force (m:=8) hp ha big eq
  have low : 2^a-1 ≤ cap 16 a := Nat.le_mul_of_pos_left _ (lcm_pos _)
  have high := big.2.1
  have safe : ¬p∣2^a-1 := fun v => (show 2^a-1<p by omega).not_ge (Nat.le_of_dvd (rest_pos ha) v)
  have f := permits lt late eq
  rw [even_kind hp big.1] at f
  exact ⟨c,w,coded hp big.1 safe s,s.low.congr hp safe,f⟩

end Window.Cofactor
