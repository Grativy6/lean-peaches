import PrimeStep
noncomputable section
namespace Window.Three
open Window.K Window.Warning Window.Exponents Window.Prefix Finset

variable {k Q m N d j i q a b t r L x y : ℕ}
variable {S : Finset ℕ}

/-- After fixing the remainder modulo m, how many steps of size m
    does it take to return to the same phase modulo d? -/
def turns (m d : ℕ) := d / d.gcd m

theorem positive (hd : 0<d) (m : ℕ) : 0<turns m d :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d m))
    (Nat.gcd_pos_of_pos_left _ hd)

theorem turns_iff (hd : 0<d) : d∣m*t ↔ turns m d∣t := by
  let g := d.gcd m
  have pg : 0<g := Nat.gcd_pos_of_pos_left _ hd
  have cop : (turns m d).Coprime (m/g) := Nat.coprime_div_gcd_div_gcd pg
  have l : g * turns m d = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have r : g * (m/g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have h : d∣m*t ↔ turns m d ∣ (m/g)*t := by
    conv_rhs => rw [←Nat.mul_dvd_mul_iff_left pg,←Nat.mul_assoc,l,r]
  exact h.trans ⟨fun w => cop.dvd_of_dvd_mul_left w,fun w => dvd_mul_of_dvd_right w _⟩

theorem least_turns (hd : 0<d) (m : ℕ) :
    IsLeast {t : ℕ | 0<t ∧ d∣m*t} (turns m d) :=
  ⟨⟨positive hd _,(turns_iff hd).mpr (dvd_refl _)⟩,
    fun _ h => Nat.le_of_dvd h.1 ((turns_iff hd).mp h.2)⟩

theorem compress (loop : 2^d ≡ 1 [MOD q]) (div : d ∣ m*t) (a j : ℕ) :
    2^(a+m*j) ≡ 2^(a+m*(j%t)) [MOD q] :=
  roll (enlarge div loop) (((Nat.mod_modEq j t).symm.mul_left' m).add_left a)

def reading (m q a v : ℕ) := ∃ b, b%m=a ∧ 2^b%q=v

theorem all_readings (ha : a<m) (cycle : 2^d ≡ 1 [MOD q])
    (div : d∣m*t) (pt : 0<t) :
    reading m q a y ↔ ∃ i<t, 2^(a+m*i)%q=y := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    have e := Nat.mod_add_div b m
    rw [hb] at e
    refine ⟨(b/m)%t,Nat.mod_lt _ pt,?_⟩
    have eq := (compress cycle div a (b/m)).symm
    rw [e] at eq
    exact eq
  rintro ⟨j,_,v⟩
  exact ⟨a+m*j,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha],v⟩

theorem exact_readings (ha : a<m) (hd : 0<d) (cycle : 2^d ≡ 1 [MOD q]) :
    reading m q a y ↔ ∃ i<turns m d, 2^(a+m*i)%q=y :=
  all_readings ha cycle ((least_turns hd m).1.2) (positive hd _)

def commonTurns (S : Finset ℕ) (m : ℕ) (period : ℕ → ℕ) :=
  S.lcm (fun q => turns m (period q))

theorem shared_iff_dvd {period : ℕ → ℕ} (pos : ∀ p∈S, 0<period p) :
    commonTurns S m period ∣ t ↔ ∀ p∈S, period p ∣ m*t := by
  constructor
  · intro h p hp
    apply (turns_iff (pos _ hp)).mpr
    exact dvd_trans (Finset.dvd_lcm (f:=fun q => turns m (period q)) hp) h
  intro h
  exact Finset.lcm_dvd fun p hp => (turns_iff (pos _ hp)).mp (h _ hp)

theorem shared_least {period : ℕ → ℕ} (pos : ∀ p∈S, 0<period p) (m : ℕ) :
    IsLeast {t : ℕ | 0<t ∧ ∀ p∈S, period p ∣ m*t} (commonTurns S m period) := by
  have pt : 0<commonTurns S m period :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
      (fun q h => (positive (pos q h) m).ne'))
  exact ⟨⟨pt,(shared_iff_dvd pos).mp (dvd_refl _)⟩,
    fun t h => Nat.le_of_dvd h.1 ((shared_iff_dvd pos).mpr h.2)⟩

/-- The index i has to be chosen once for the entire bank. -/
theorem one_index (hk : 2≤k) (ha : a<m)
    {period : ℕ → ℕ} (ok : ∀ q∈primes Q k, 0<period q ∧ 2^(period q) ≡ 1 [MOD q]) :
    Reaches Q k m a ↔
      ∃ i<commonTurns (primes Q k) m period,
        ∀ q∈primes Q k, Possible q k (a+m*i) := by
  let T := commonTurns (primes Q k) m period
  have ready := (shared_least (S:=primes Q k) (period:=period) (fun q h => (ok q h).1) m).1
  constructor
  · rintro ⟨n,b,fit,rem⟩
    refine ⟨(b/m)%T,Nat.mod_lt _ ready.1,?_⟩
    intro q member
    obtain ⟨p,h,u⟩ := prime_key.mp member
    have eq := compress (ok q member).2 (ready.2 q member) a (b/m)
    have e := Nat.mod_add_div b m
    rw [rem] at e
    rw [e] at eq
    exact ⟨n,(fit p h u).trans eq⟩
  rintro ⟨i,_,each⟩
  have all : feasible Q k (a+m*i) := fun p h lo hi => each p (prime_key.mpr ⟨h,lo,hi⟩)
  obtain ⟨n,test⟩ := (shared_iff hk).mpr all
  exact ⟨n,_,test,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]⟩

theorem finite_test (hk : 2≤k) (ha : a<m) :
    Reaches Q k m a ↔
      ∃ i<commonTurns (primes Q k) m (fun q => q-1),
        ∀ q∈primes Q k, ∃ n<q, ways n k ≡ 2^(a+m*i) [MOD q] := by
  rw [one_index hk ha (period:=fun q => q-1) (by
    intro q h
    obtain ⟨p,l,_⟩ := prime_key.mp h
    exact ⟨Nat.sub_pos_of_lt p.one_lt,fermat p (by omega)⟩)]
  constructor
  · rintro ⟨i,lo,w⟩
    refine ⟨i,lo,fun q h => ?_⟩
    obtain ⟨p,l,_⟩ := prime_key.mp h
    obtain ⟨n,v⟩ := w q h
    exact ⟨n%q,Nat.mod_lt n p.pos,(Window.Inside.row_digit p (Nat.mod_modEq n q) l).trans v⟩
  rintro ⟨i,lo,w⟩
  refine ⟨i,lo,fun q h => ?_⟩
  obtain ⟨n,_,v⟩ := w q h
  exact ⟨n,v⟩

end Window.Three
