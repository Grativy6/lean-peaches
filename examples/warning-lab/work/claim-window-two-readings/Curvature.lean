import PascalError

/- The difference between consecutive slopes. A large shift appears
   twice in the cross term. Its two copies supply one extra factor of
   two, and the lag cannot appear twice below column 2p. -/
namespace Window.Samples
open Window.K Window.Warning

def curve (m a : ℕ) : Grid :=
  delta (2^(m+a)) (delta (2^(m+a)) total)

theorem curve_pascal (m a : ℕ) : Pascal (curve m a) :=
  (total_pascal.differenced _).differenced _

theorem curve_eq (m a n k : ℕ) (hi : k < 2*2^m) :
    curve m a n k = err m a (err m a total) n k +
      2^(a+1) * lag (2^m) (err m a total) n k := by
  unfold curve err delta lag
  by_cases low : 2^m ≤ k
  · simp only [ite_eq_left low, ite_eq_right (show ¬2^m ≤ k-2^m by omega)]
    ring
  · simp [low]

theorem two_extra (m a n k : ℕ) (hi : k < 2*2^m) :
    (2:ℤ)^(2*a+2) ∣ curve m a n k := by
  rw [curve_eq _ _ _ _ hi,show 2*a+2=a+1+(a+1) by omega,pow_add]
  apply dvd_add
  · exact scaled (total_pascal.error _ _) _ _ _ _ hi _
      (fun j hj => err_total _ _ _ _ (by omega))
  apply mul_dvd_mul (dvd_refl _)
  rw [lag]
  split
  · exact err_total _ _ _ _ (by omega)
  · exact dvd_zero _

theorem sharp_corner (m a n : ℕ) :
    (2:ℤ)^(2*a+3) ∣ curve (m+1) a n (2^(m+1)) - 2^(2*a+2) := by
  let p := 2^(m+1)
  let q := 2^(m+1+a)
  have pos : 0 < p := Nat.two_pow_pos _
  have p' : p = 2*2^m := Nat.pow_succ'
  let g : Grid := fun x j => err (m+1) a total x j -
      (2:ℤ)^(a+1)*lag (2^m) total x j
  have pg : Pascal g := (total_pascal.error _ _).subSMul (total_pascal.lagged _) _
  have low (x j : ℕ) (lt : j < p) : g x j = err m (a+1) total x j := by
    unfold g err delta
    have no : lag (2^(m+1)) total x j = 0 := ite_eq_right (by omega)
    rw [no,mul_zero,sub_zero,show m+1+a=m+(a+1) by omega]
  have gz : g n 0 = 0 := by
    rw [low n 0 pos]
    simp [err,delta,lag,total,zero_limit]
  have e := scaled pg (m+1) a n p (by omega) ((2:ℤ)^(a+2))
    (fun j hj => by rw [low _ _ hj]; exact err_total _ _ _ _ (by omega))
  have ge : err (m+1) a g n p = g (n+q) p - g n p := by
    rw [err,delta,lag,ite_eq_left (show 2^(m+1) ≤ p from le_rfl),
      show p-2^(m+1)=0 from Nat.sub_self _,gz,mul_zero,sub_zero]
  rw [ge,←pow_add,show a+2+(a+1)=2*a+3 by omega] at e
  have shift (x : ℕ) :
      g x p = delta q total x p - 2^a - 2^(a+1)*total x (2^m) := by
    have eq : p-2^m=2^m := by omega
    unfold g
    rw [err,lag,lag,ite_eq_left (show 2^(m+1) ≤ p from le_rfl),
      show p-2^(m+1)=0 from Nat.sub_self _,ite_eq_left (show 2^m ≤ p by omega),
      eq,show total x 0 = 1 by simp [total,zero_limit],mul_one]
  have small := err_total m (a+1) n (2^m) (by omega)
  rw [err,lag,ite_eq_left le_rfl,Nat.sub_self,show total n 0 = 1 by simp [total,zero_limit],
    mul_one,show m+(a+1)=m+1+a by omega] at small
  have extra := mul_dvd_mul (dvd_refl ((2:ℤ)^(a+1))) small
  rw [←pow_add,show a+1+(a+1+1)=2*a+3 by omega] at extra
  rw [shift,shift] at e
  refine (dvd_add e extra).trans (dvd_of_eq ?_)
  unfold curve delta q p
  ring

theorem corner_fails (m a n : ℕ) :
    ¬(2:ℤ)^(2*a+3) ∣ curve (m+1) a n (2^(m+1)) := by
  intro d
  have no := dvd_sub d (sharp_corner m a n)
  rw [sub_sub_cancel] at no
  have nn : 2^(2*a+3) ∣ (2:ℕ)^(2*a+2) := by exact_mod_cast no
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp nn
  omega

theorem one_witness (m a n k : ℕ) (lo : 2^(m+1) ≤ k) :
    ∃ j ≤ k-2^(m+1), ¬(2:ℤ)^(2*a+3) ∣ curve (m+1) a (n+j) k := by
  induction k generalizing n with
  | zero => have := Nat.two_pow_pos (m+1);omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le lo with e|lt
    · exact ⟨0,by omega,by rw [Nat.add_zero,←e];exact corner_fails _ _ _⟩
    obtain ⟨j,bound,fail⟩ := ih n (by omega)
    by_cases d : (2:ℤ)^(2*a+3) ∣ curve (m+1) a (n+j) (k+1)
    · refine ⟨j+1,by omega,?_⟩
      rw [←Nat.add_assoc,(curve_pascal _ _).add]
      exact fun e => fail ((dvd_add_right d).mp e)
    · exact ⟨j,by omega,d⟩

end Window.Samples
