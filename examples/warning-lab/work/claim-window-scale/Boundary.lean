import Further
import UniqueFit
namespace Window.Scale
open Window.EvenRoot Window.Turn Window.K Window.Warning

theorem first_opposite {m n b d t : ℕ} (pos : 0<m)
    (u : Uniform m t) (h : ways n (2*m)=2^b) (paid : Paid m d (shift (2*m) n)) :
    (∀ i<d+t, (word m b d).testBit i=signBit m) ∧
      (word m b d).testBit (d+t)=(!signBit m) := by
  have a := strips pos h paid
  have low := cheaper pos h paid
  rw [credit_exact u] at a low
  refine ⟨low,?_⟩
  have q := trim (Nat.two_pow_pos _) (signBit m) a
  have eq := congrArg (Nat.cast : ℕ → ℤ) q
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at eq
  rw [closer pos h paid,pow_add,mul_assoc] at eq
  obtain ⟨z,e⟩ := u n
  unfold row at e
  have w := mul_left_cancel₀ (by positivity : (2:ℤ)^d≠0) eq
  rw [e] at w
  have j := mul_left_cancel₀ (by positivity : (2:ℤ)^t≠0) w
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have aux (x : ℕ) (b : Bool) (e : (x:ℤ)+b.toNat=2*z+1) :
      decide (x%2=1)=(!b) := by
    cases b
    · change (x:ℤ)+0=2*z+1 at e
      exact decide_eq_true (by omega)
    · change (x:ℤ)+1=2*z+1 at e
      exact decide_eq_false (by omega)
  exact aux _ _ j

def AtEnd (u d : ℕ) : Prop := (∀ i<d, u.testBit i=true) ∧ u.testBit d=false

theorem end18 {n b : ℕ} (late : Late 9 n) (h : ways n 18=2^b) :
    AtEnd (word 9 b 33554364) 33554375 := by
  have p := linear_pay (by decide) room18.ready setup18.2.2.1
    (initial_done (.inl rfl) late) (by decide : 33554364+68≤33554432)
  have t := first_opposite (by decide) row18 h p
  rw [sign18] at t
  exact t

theorem end20 {n b : ℕ} (late : Late 10 n) (h : ways n 20=2^b) :
    AtEnd (word 10 b 33554355) 33554382 := by
  have p := linear_pay (by decide) room20.ready setup20.2.2.1
    (initial_done (.inr rfl) late) (by decide : 33554355+77≤33554432)
  have t := first_opposite (by decide) row20 h p
  rw [sign20] at t
  exact t

theorem two18 (v : ℕ) (hv : 33554432≤v) (s : Finset ℕ)
    (fits : ∀ n∈s, BandHit 9 v 3728263 n) : s.card≤2 :=
  two_max (later room18 hv) s fits

theorem two20 (v : ℕ) (hv : 33554432≤v) (s : Finset ℕ)
    (fits : ∀ n∈s, BandHit 10 v 3355438 n) : s.card≤2 :=
  two_max (later room20 hv) s fits

end Window.Scale
