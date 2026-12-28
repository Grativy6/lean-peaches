import ClockPeriod

/- Room A. Which moduli really require all k consecutive comparisons?
   Work with the actual partial Pascal sums at both starting rows. -/
namespace LastStep
open Window.K Window.Warning Window.Periods

def once (p m : ℕ) := p ∣ m ∧ ¬p*p ∣ m
def special (m : ℕ) := once 2 m ∨ once 3 m
def sharp (m k : ℕ) := ∃ n d, Run m k d n (k-1) ∧ ¬Tail m k d n

theorem bind (m k d x y : ℕ) (e : x % period m k = y % period m k) :
    ways (x+d) k ≡ ways (y+d) k [MOD m] := by
  have step (u r : ℕ) : ways (u+period m k*r) k ≡ ways u k [MOD m] :=
    (exact_tail _ _ _ 0).mpr (dvd_mul_right _ _) u (Nat.zero_le _)
  have reduce (z : ℕ) : ways (z+d) k ≡ ways (z%period m k+d) k [MOD m] := by
    have t := step (z%period m k+d) (z / period m k)
    rwa [Nat.add_right_comm,Nat.mod_add_div] at t
  exact (reduce x).trans (by rw [e]; exact (reduce y).symm)

theorem columns {m k d n : ℕ} (H : Run m k d n (k-1)) :
    ∀ j, 2≤j → j≤k → Agree m j d n := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro j l hi
    by_cases e : j=k+1
    · subst j
      exact H 0 (by omega)
    rw [show k+1-1=k-1+1 by omega] at H
    exact ih (shorten H) j l (by omega)

theorem climb {m k d n : ℕ} (H : ∀ j, 1≤j → j≤k → Agree m j d n) :
    ∀ x, Agree m k d x := by
  induction k with
  | zero => intro x; simp [Agree,zero_limit,Nat.ModEq]
  | succ k ih =>
    intro x
    have e := ih (fun j l h => H _ l (by omega))
    exact (constant e x).mpr ((constant e n).mp (H _ (by omega) le_rfl))

theorem last_test {m k d n : ℕ} (K : 0<k) (H : Run m k d n (k-1)) :
    Tail m k d n ↔ m ∣ d := by
  constructor
  · intro h
    simpa using (tail_iff _ _ _ _).mp h 1 (by decide) K
  · intro D x _
    apply climb (n:=n)
    intro j L U
    by_cases e : j=1
    · subst j
      rw [Agree,one_count,one_count,Nat.add_right_comm]
      exact ((Nat.modEq_zero_iff_dvd.mpr D).add_left (n+1))
    exact columns H _ (by omega) U

def P2 (x : ℤ) := x*x+x+2
def P3 (x : ℤ) := x^3+5*x+6
def P4 (x : ℤ) := x^4-2*x^3+11*x^2+14*x+24

theorem count2 (n : ℕ) : 2*(ways n 2:ℤ)=P2 n := by
  have h := congrArg (fun a : ℕ => (a:ℤ)) (quadratic n)
  push_cast at h
  unfold P2;linear_combination h

theorem count3 (n : ℕ) : 6*(ways n 3:ℤ)=P3 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ways];push_cast
    have l := count2 n
    unfold P2 at l
    unfold P3 at *
    linear_combination ih + 3*l

theorem count4 (n : ℕ) : 24*(ways n 4:ℤ)=P4 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ways];push_cast
    have l := count3 n
    unfold P3 at l
    unfold P4 at *
    linear_combination ih + 4*l

theorem combine (x d : ℤ) :
    let a := P2 (x+d)-P2 x
    let b := P3 (x+d)-P3 x
    let c := P4 (x+d)-P4 x
    c+4*b-(2*x*x+2*x*d+d*d+2*x+d+10)*a=24*d ∧
    4*b-3*(2*x+d-1)*a=(d*d+23)*d := by
  unfold P2 P3 P4
  constructor <;> ring

theorem bill (m n d : ℕ) (a : Agree m 2 d n) (b : Agree m 3 d n) (c : Agree m 4 d n) :
    m ∣ 24*d ∧ m ∣ (d*d+23)*d := by
  have lift (j : ℕ) (h : Agree m j d n) (w : ℤ) :
      (m:ℤ) ∣ w*(ways (n+d) j:ℤ)-w*ways n j := by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right (Nat.modEq_iff_dvd.mp (Nat.ModEq.symm h)) _
  have u := lift 2 a 2
  have v := lift 3 b 6
  have z := lift 4 c 24
  rw [count2,count2,Nat.cast_add] at u
  rw [count3,count3,Nat.cast_add] at v
  rw [count4,count4,Nat.cast_add] at z
  obtain ⟨e,f⟩ := combine n d
  rw [← Int.natCast_dvd_natCast,← Int.natCast_dvd_natCast]
  push_cast
  rw [←e,←f]
  exact ⟨dvd_sub (dvd_add z (dvd_mul_of_dvd_right v 4)) (dvd_mul_of_dvd_right u _),
    dvd_sub (dvd_mul_of_dvd_right v 4) (dvd_mul_of_dvd_right u _)⟩

theorem reduce4 (j x : ℕ) (l : j≤4) : ways x j ≡ ways (x%16) j [MOD 4] := by
  have divisors : ∀ i : Fin 5, 0 < i.val → 4 ∣ Nat.choose 16 i.val := by decide +kernel
  have ok : period 4 j ∣ 16 := (all_moduli 4 j 16).mp
    (fun i g h => divisors ⟨i,by omega⟩ g)
  exact bind 4 j 0 x (x%16) (Nat.mod_mod_of_dvd x ok).symm

theorem even (m n d : ℕ) (m4 : 4 ∣ m) (a : Agree m 2 d n)
    (b : Agree m 3 d n) (c : Agree m 4 d n) : 2 ∣ d := by
  have tab : ∀ x y : Fin 16, ways x.val 2%4 = ways y.val 2%4 →
      ways x.val 3%4 = ways y.val 3%4 → ways x.val 4%4 = ways y.val 4%4 →
      x.val%2=y.val%2 := by decide +kernel
  have test (j : ℕ) (l : j≤4) (h : Agree m j d n) :
      ways ((n+d)%16) j ≡ ways (n%16) j [MOD 4] :=
    (reduce4 _ _ l).symm.trans (((show ways (n+d) j ≡ ways n j [MOD m] from h).of_dvd m4).trans
      (reduce4 _ _ l))
  have e := tab ⟨(n+d)%16, Nat.mod_lt _ (by decide)⟩ ⟨n%16,Nat.mod_lt _ (by decide)⟩
    (test 2 (by decide) a) (test 3 (by decide) b) (test 4 (by decide) c)
  change (n+d)%16%2=n%16%2 at e
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16),Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] at e
  omega

theorem small_prime (p : ℕ) (pr : p.Prime) (h : p ∣ 24) : p=2 ∨ p=3 := by
  change p ∣ 2^3*3 at h
  rcases pr.dvd_mul.mp h with t|t
  · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp (pr.dvd_of_dvd_pow t)).resolve_left pr.ne_one)
  · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp t).resolve_left pr.ne_one)

theorem requires_last {m k : ℕ} (K : 4≤k) (s : sharp m k) : special m := by
  obtain ⟨n,d,w,bad⟩ := s
  have a := columns w 2 (by decide) (by omega)
  have b := columns w 3 (by decide) (by omega)
  have c := columns w 4 (by decide) K
  obtain ⟨h,f⟩ := bill m n d a b c
  have paid : m ∣ Nat.gcd 24 (d*d+23) * d := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd h f
  have gcd : ¬Nat.Coprime m (Nat.gcd 24 (d*d+23)) :=
    fun r => bad ((last_test (by omega) w).mpr (r.dvd_of_dvd_mul_left paid))
  obtain ⟨p,pr,t⟩ := Nat.exists_prime_and_dvd gcd
  have pm := dvd_trans t (Nat.gcd_dvd_left _ _)
  have pg := dvd_trans t (Nat.gcd_dvd_right _ _)
  have p24 := dvd_trans pg (Nat.gcd_dvd_left _ _)
  have p23 := dvd_trans pg (Nat.gcd_dvd_right _ _)
  have ne : ¬ p ∣ d := by
    intro v
    have j := (Nat.dvd_add_right (dvd_mul_of_dvd_left v d)).mp p23
    rcases small_prime p pr p24 with rfl|rfl <;> omega
  rcases small_prime p pr p24 with rfl|rfl
  · exact Or.inl ⟨pm,fun m4 => ne (even m n d m4 a b c)⟩
  · refine Or.inr ⟨pm,fun m9 => ?_⟩
    have p9 : 9 ∣ 24*d := dvd_trans m9 h
    omega

theorem primes {m k p : ℕ} (pos : 0<m) (K : 0<k) (P : p.Prime)
    (h : p ∣ period m k) : p ∣ m := by
  have f := P.factorization_pos_of_dvd (period_pos pos k).ne' h
  by_contra bad
  have n : p ∉ m.primeFactors := fun e => bad (Nat.mem_primeFactors.mp e).2.1
  rw [period_at pos K p,Nat.factorization_eq_zero_of_not_dvd bad,ite_eq_right n] at f
  omega

theorem lift {p m k n z : ℕ} (K : 0<k) (P : p.Prime) (M : once p m)
    (first : Run p k z n (k-1)) (different : ¬p∣z) : sharp m k := by
  obtain ⟨⟨w,rfl⟩,e⟩ := M
  have pos : 0<w := by
    by_contra! v
    have wz : w=0 := by omega
    exact e (by simp [wz])
  have rel := P.coprime_iff_not_dvd.mpr (show ¬p∣w from fun h => e (Nat.mul_dvd_mul_left _ h))
  have cop : Nat.Coprime (period p k) (period w k) := by
    apply Nat.coprime_of_dvd
    intro q Q A B
    have eq := ((Nat.dvd_prime P).mp (primes P.pos K Q A)).resolve_left Q.ne_one
    have g := primes pos K Q B
    exact (P.coprime_iff_not_dvd.mp rel) (eq ▸ g)
  obtain ⟨d,dp,dw⟩ := Nat.chineseRemainder cop z 0
  have a : Run (p*w) k d n (k-1) := by
    intro i I
    rw [Agree,←Nat.modEq_and_modEq_iff_modEq_mul rel]
    exact ⟨(bind p k 0 (n+i+d) (n+i+z) (dp.add_left _)).trans (first i I),
      (exact_tail w k d (n+i)).mpr (Nat.modEq_zero_iff_dvd.mp dw) _ le_rfl⟩
  refine ⟨n,d,a,?_⟩
  intro late
  have dv : p ∣ period p k := by
    rw [period,ite_eq_right K.ne']
    exact dvd_mul_right _ _
  exact different ((dp.dvd_iff dv).mp (dvd_trans (dvd_mul_right p w)
    ((last_test K a).mp late)))

theorem two (k : ℕ) : Run 2 k 1 1 (k-1) := by
  intro i l
  rw [Agree,saturated _ _ (by omega),saturated _ _ (by omega : 1+i ≤ k)]
  exact ((Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (by omega : 1≤1+i+1)))).trans
    (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (by omega : 1≤1+i))).symm

theorem three (k : ℕ) : Run 3 k 2 0 (k-1) := by
  intro i l
  rw [Agree,saturated _ _ (by omega),saturated _ _ (by omega : 0+i ≤ k),
    Nat.pow_add _ _ 2,Nat.ModEq]
  change 2^(0+i)*4%3=_
  omega

theorem special_tie {m k : ℕ} (K : 0<k) (G : special m) : sharp m k := by
  rcases G with a|a
  · exact lift K Nat.prime_two a (two k) (by decide)
  · exact lift K (by decide : Nat.Prime 3) a (three k) (by decide)

theorem iff_last (m k : ℕ) (K : 4≤k) : sharp m k ↔ special m :=
  ⟨requires_last K,special_tie (by omega)⟩

theorem late (m k a b : ℕ) (P : 0<m) (H : sharp m k) :
    ∃ n d, a≤n ∧ b≤d ∧ Run m k d n (k-1) ∧ ¬Tail m k d n := by
  obtain ⟨x,y,w,t⟩ := H
  let q := period m k
  have pos : 0<q := period_pos P k
  have le (z : ℕ) : z ≤ q*z := Nat.le_mul_of_pos_left z pos
  have eq (c z : ℕ) : c+q*z ≡ c [MOD q] := Nat.add_mul_mod_self_left _ _ _
  refine ⟨x+q*a,y+q*b,by have := le a;omega,by have := le b;omega,?_,?_⟩
  · intro i I
    have A := (eq x a).add_right i
    have B := A.add (eq y b)
    exact (bind m k 0 _ _ B).trans ((w i I).trans (bind m k 0 _ _ A).symm)
  · rw [exact_tail,(Nat.dvd_add_left (dvd_mul_right q b))]
    exact fun d => t ((exact_tail m k y x).mpr d)

theorem uniform (k w : ℕ) :
    (∀ m n d, Run m k d n w → Tail m k d n) ↔ k ≤ w := by
  constructor
  · intro small
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨n,d,W,T⟩ := special_tie (show 0<k by omega) (show special 2 by
      exact Or.inl ⟨dvd_refl _,by decide⟩)
    exact T (small 2 n d (fun i l => W i (by omega)))
  · intro big m n d H
    exact fun r _ => finite_test (n:=n) (fun i l => H i (by omega)) r

theorem modulus_one (k : ℕ) : ¬sharp 1 k := by
  rintro ⟨n,d,_,h⟩
  exact h (fun r _ => by simp [Agree,Nat.ModEq,Nat.mod_one])

theorem first_two (m k : ℕ) (p : 0<m) (K : k=1 ∨ k=2) : sharp m k ↔ 1<m := by
  constructor
  · intro h
    by_contra! l
    obtain rfl : m=1 := by omega
    exact modulus_one k h
  · intro G
    have W : Run m k 1 (m-1) (k-1) := by
      intro i I
      obtain rfl : i=0 := by omega
      obtain rfl : k=2 := by omega
      rw [Nat.add_zero,Agree,ways,one_count, Nat.sub_add_cancel p]
      exact Nat.add_mod_right _ _
    exact ⟨m-1,1,W,fun h => (Nat.not_dvd_of_pos_of_lt (by decide) G)
      ((last_test (by omega) W).mp h)⟩

theorem exception : sharp 4 3 := by
  have W : Run 4 3 5 1 (3-1) := by
    intro i l
    unfold Agree Nat.ModEq
    interval_cases i <;> decide +kernel
  exact ⟨1,5,W,fun h => (by decide : ¬4 ∣ 5) ((last_test (by decide) W).mp h)⟩
end LastStep

namespace LastStep
open Window.K Window.Warning Window.Periods

theorem factors (m k x : ℕ) (M : 0<m) (K : 0<k) :
    surcharge m k ∣ x ↔ ∀ p j : ℕ, p.Prime → p ∣ m → p^j≤k → p^j ∣ x := by
  constructor
  · intro d p j hp h le
    have mem := Nat.mem_primeFactors.mpr ⟨hp,h,M.ne'⟩
    have lg := (Nat.le_log_iff_pow_le hp.one_lt K.ne').mpr le
    refine dvd_trans ((hp.pow_dvd_iff_le_factorization (factor_pos m k).ne').mpr ?_) d
    rwa [surcharge_at,ite_eq_left mem]
  · intro H
    by_cases z : x=0
    · rw [z];apply dvd_zero
    rw [←Nat.factorization_le_iff_dvd (factor_pos m k).ne' z]
    intro p
    rw [surcharge_at]
    split
    · rename_i mem
      obtain ⟨hp,h,_⟩ := Nat.mem_primeFactors.mp mem
      exact (hp.pow_dvd_iff_le_factorization z).mp
        (H p _ hp h (Nat.pow_log_le_self _ K.ne'))
    · exact Nat.zero_le _

theorem first_miss {m k n d : ℕ} (K : 0<k) (W : Run m k d n (k-1)) :
    Agree m k d (n+(k-1)) ↔ m∣d := by
  rw [←last_test K W]
  refine ⟨fun a => ?_,fun h => h _ (by omega)⟩
  have all : Run m k d n k := by
    intro i l
    by_cases e : i=k-1
    · exact e.symm ▸ a
    · exact W _ (by omega)
  exact (exact_tail ..).mpr ((window ..).mp all)

theorem worked : Run 42 17 1568 0 16 ∧ ¬Agree 42 17 1568 16 := by
  have e : ∀ i : Fin 16, (along (i.val+1568) 17).2%42=(along i.val 17).2%42 := by
    decide +kernel
  have w : Run 42 17 1568 0 16 := by
    intro i l
    have q := e ⟨i,l⟩
    rw [along_exact,along_exact] at q
    rw [Nat.zero_add]
    exact q
  exact ⟨w,fun h => (by decide : ¬42∣1568) ((first_miss (by decide : 0<17) w).mp h)⟩
end LastStep
