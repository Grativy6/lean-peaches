import AllLimits

/- Fixed-size readings before the large-exponent argument.
   The predicates below concern every later row, including false alarms. -/
namespace ThreeGates
open Window.K Window.Warning
set_option maxHeartbeats 2000000

def Later (k n : ℕ) := 2*k+1 < n
def Zeros (k d n : ℕ) := 2^d ∣ ways n k
def Floor (k d b : ℕ) := ∀ n, Later k n → Zeros k d n → b ≤ n
def Gate (k cap d : ℕ) := ∀ n, Later k n → Zeros k d n → 2^cap ≤ ways n k

theorem high {k d b cap : ℕ} (pos : 0<k) (f : Floor k d b) (h : 2^cap ≤ ways b k) :
    Gate k cap d := by
  intro n l z
  exact h.trans ((monotone_nat_of_le_succ (f := fun i => ways i k)
    (fun i => (grows i k pos).le)) (f n l z))

theorem price {k cap d : ℕ} (g : Gate k cap (d+1)) (b : ℕ) (l : Later k b)
    (z : Zeros k d b) (h : ways b k < 2^cap) (i : ℕ) : Gate k cap i ↔ d+1 ≤ i := by
  constructor
  · intro G
    by_contra! I
    exact h.not_ge (G b l (dvd_trans (pow_dvd_pow 2 (by omega : i≤d)) z))
  · intro I n w e
    exact g n w (dvd_trans (pow_dvd_pow 2 I) e)

theorem depth {k n : ℕ} (pos : 0 < k) (l : Later k n) (h : Extra n k) : Zeros k (2*k) n := by
  have le : 2^(2*k) ≤ ways n k := by
    rw [← (odd_half k).1]
    exact (monotone_nat_of_le_succ (f := fun i => ways i k)
      (fun i => (grows i k pos).le)) (Nat.le_of_lt l)
  obtain ⟨_,b,e⟩ := (power_iff n k).mp h
  unfold Zeros
  rw [e] at le ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le)

theorem chain {k d cap n : ℕ} (pos : 0 < k) (f : Gate k d (2*k)) (g : Gate k cap d)
    (l : Later k n) (h : Extra n k) : 2^cap ≤ ways n k := by
  have le := f n l (depth pos l h)
  obtain ⟨_,b,e⟩ := (power_iff n k).mp h
  apply g n l
  unfold Zeros
  rw [e] at le ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le)

-- The divided difference in the original four-swap file spends one
-- factor of two. Use that calculation here with 11 places rather than 29.
open Four in
theorem match4 (n : ℤ) (big : 2^11 ∣ f n) : ∃ i, n ≡ seed i [ZMOD (2:ℤ)^10] := by
  let i : I := ⟨(n%4).toNat,by omega⟩
  refine ⟨i,?_⟩
  have sd := good_seeds i
  have hi : n%4=i.val := by unfold i; simp;omega
  have a : (n:ZMod 4) = (seed i:ZMod 4) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (show n % 4 = seed i % 4 by omega)
  have eq : q n (seed i) ≡ der (seed i) [ZMOD 4] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
    unfold q der
    push_cast
    rw [a]
    ring
  have e : q n (seed i)%4=2 := eq.eq.trans sd.2.2
  let u := q n (seed i)/2
  have ue : q n (seed i)=u*2 := by unfold u;omega
  have cp : IsCoprime (2:ℤ) u := Int.prime_two.coprime_iff_not_dvd.mpr (by unfold u;omega)
  have h : (2:ℤ)^11 ∣ (n-seed i)*q n (seed i) := by
    rw [diff]
    exact dvd_sub big (dvd_trans (pow_dvd_pow (2:ℤ) (by decide : 11≤30)) sd.2.1)
  rw [ue,←mul_assoc,show (2:ℤ)^11=2^10*2 by norm_num] at h
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr
    (cp.pow_left.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_right (by norm_num : (2:ℤ) ≠ 0)).mp h)))

theorem start4 : Floor 4 8 483 := by
  intro n l z
  have h : 2^11 ∣ Four.f (n:ℤ) := by
    rw [← quartic]
    obtain ⟨b,hb⟩ := z
    exact ⟨3*b, by rw [hb];push_cast;ring⟩
  obtain ⟨i,m⟩ := match4 _ h
  have tab : ∀ j, Four.seed j % 1024 = 9 ∨ 483 ≤ Four.seed j % 1024 := by decide +kernel
  have hr : (n:ℤ)%1024 = Four.seed i % 1024 := m.eq
  specialize tab i
  unfold Later at l
  omega

theorem start6 : Floor 6 12 1829 := by
  intro n l z
  have h : 2^(12+4) ∣ Six.f (n:ℤ) := by
    rw [← sextic]
    obtain ⟨b,hb⟩ := z
    exact ⟨45*b, by rw [hb];push_cast;ring⟩
  obtain ⟨i,m⟩ := Six.matches_seed _ 12 (by decide) (by decide) h
  have tab : ∀ j, Six.seed j % 4096 = 13 ∨ Six.seed j % 4096 = 1130 ∨ Six.seed j % 4096 = 1604 ∨
      1829 ≤ Six.seed j % 4096 := by decide +kernel
  have hr : (n:ℤ)%4096 = Six.seed i % 4096 := m.eq
  specialize tab i
  unfold Later at l
  have not1130 : n ≠ 1130 := by intro e; subst n; exact (by decide : ¬ (2:ℤ)^16 ∣ Six.f (1130:ℤ)) h
  have not1604 : n ≠ 1604 := by intro e; subst n; exact (by decide : ¬ (2:ℤ)^16 ∣ Six.f (1604:ℤ)) h
  omega

theorem next6 : Floor 6 19 227109 := by
  intro n l z
  have h : 2^(19+4) ∣ Six.f (n:ℤ) := by
    rw [← sextic]
    obtain ⟨b,hb⟩ := z
    exact ⟨45*b, by rw [hb];push_cast;ring⟩
  obtain ⟨i,m⟩ := Six.matches_seed _ 19 (by decide) (by decide) h
  have tab : ∀ j, Six.seed j % 524288 = 13 ∨ Six.seed j % 524288 = 11939 ∨
      227109 ≤ Six.seed j % 524288 := by decide +kernel
  have hr : (n:ℤ)%524288 = Six.seed i % 524288 := m.eq
  specialize tab i
  unfold Later at l
  have not11939 : n ≠ 11939 := by intro e; subst n; exact (by decide : ¬ (2:ℤ)^23 ∣ Six.f (11939:ℤ)) h
  omega

theorem start8 : Floor 8 16 7941 := by
  intro n l z
  have h : 2^(19+4) ∣ Eight.f (n:ℤ) := by
    rw [← octic]
    obtain ⟨b,hb⟩ := z
    exact ⟨315*b, by rw [hb];push_cast;ring⟩
  obtain ⟨i,m⟩ := Eight.matches_seed _ 19 (by decide) (by decide) h
  have tab : ∀ j, Eight.seed j % 524288 = 17 ∨
      7941 ≤ Eight.seed j % 524288 := by decide +kernel
  have hr : (n:ℤ)%524288 = Eight.seed i % 524288 := m.eq
  specialize tab i
  unfold Later at l
  omega

theorem next8 : Floor 8 18 291106 := by
  intro n l z
  have h : 2^(21+4) ∣ Eight.f (n:ℤ) := by
    rw [← octic]
    obtain ⟨b,hb⟩ := z
    exact ⟨315*b, by rw [hb];push_cast;ring⟩
  obtain ⟨i,m⟩ := Eight.matches_seed _ 21 (by decide) (by decide) h
  have tab : ∀ j, Eight.seed j % 2097152 = 17 ∨
      291106 ≤ Eight.seed j % 2097152 := by decide +kernel
  have hr : (n:ℤ)%2097152 = Eight.seed i % 2097152 := m.eq
  specialize tab i
  unfold Later at l
  omega

theorem gate4at8 : Gate 4 26 8 := by
  apply high (by decide) start4
  have eq := quartic 483
  rw [show Four.f ((483:ℕ):ℤ) = 24 * 2258373888 by decide] at eq
  omega

theorem price4 (d : ℕ) : Gate 4 26 d ↔ 8 ≤ d := by
  have eq := quartic 82
  rw [show Four.f ((82:ℕ):ℤ) = 24 * 1841024 by decide] at eq
  apply price (d := 7) gate4at8 82 (by unfold Later; decide) _ _ d
  · unfold Zeros; omega
  · omega

theorem gate6at12 : Gate 6 19 12 := by
  apply high (by decide) start6
  have eq := sextic 1829
  rw [show Six.f ((1829:ℕ):ℤ) = 720 * 51738590026018816 by decide] at eq
  omega

theorem gate6at19 : Gate 6 72 19 := by
  apply high (by decide) next6
  have eq := sextic 227109
  rw [show Six.f ((227109:ℕ):ℤ) = 720 * 190570802741005443705396002816 by decide] at eq
  omega

theorem price6 (d : ℕ) : Gate 6 72 d ↔ 19 ≤ d := by
  have eq := sextic 11939
  rw [show Six.f ((11939:ℕ):ℤ) = 720 * 4019276426563965157376 by decide] at eq
  apply price (d := 18) gate6at19 11939 (by unfold Later; decide) _ _ d
  · unfold Zeros; omega
  · omega

theorem gate8at16 : Gate 8 18 16 := by
  apply high (by decide) start8
  have eq := octic 7941
  rw [show Eight.f ((7941:ℕ):ℤ) = 40320 * 391189609643274540038094848 by decide] at eq
  omega

theorem gate8at18 : Gate 8 101 18 := by
  apply high (by decide) next8
  have eq := octic 291106
  rw [show Eight.f ((291106:ℕ):ℤ) = 40320 * 1278965688052116989135008735912969109504 by decide] at eq
  omega

theorem price8 (d : ℕ) : Gate 8 101 d ↔ 18 ≤ d := by
  have eq := octic 7941
  rw [show Eight.f ((7941:ℕ):ℤ) = 40320 * 391189609643274540038094848 by decide] at eq
  apply price (d := 17) gate8at18 7941 (by unfold Later; decide) _ _ d
  · unfold Zeros; omega
  · omega

theorem large4 {n : ℕ} (l : Later 4 n) (h : Extra n 4) : 2^26 ≤ ways n 4 :=
  gate4at8 n l (depth (by decide) l h)
theorem large6 {n : ℕ} (l : Later 6 n) (h : Extra n 6) : 2^72 ≤ ways n 6 :=
  chain (by decide) gate6at12 gate6at19 l h
theorem large8 {n : ℕ} (l : Later 8 n) (h : Extra n 8) : 2^101 ≤ ways n 8 :=
  chain (by decide) gate8at16 gate8at18 l h

end ThreeGates
