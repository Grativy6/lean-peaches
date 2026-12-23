import Together
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

/-- A paid warning with a prime power as the exponent of the legal count. -/
def PowerHit (n : ℕ) := 16<n ∧
  ∃ p a : ℕ, p.Prime ∧ 0<a ∧ ways n 16=2^(p^a)

theorem plain (n : ℕ) :
    PowerHit n ↔ 16<n ∧ ∃ p a : ℕ, p.Prime ∧ 0<a ∧
       (∑ j∈range 17,n.choose j)=2^(p^a) := by
  rw [PowerHit,Window.Center.standard_count]

theorem PowerHit.paid (h : PowerHit n) : Extra n 16 := by
  obtain ⟨big,p,a,_,_,eq⟩ := h
  exact (power_iff ..).mpr ⟨big,p^a,eq⟩

theorem includes_prime (h : PrimeHit n) : PowerHit n := by
  obtain ⟨big,p,prime,eq⟩ := h
  exact ⟨big,p,1,prime,by decide,by rwa [pow_one]⟩

theorem first : PowerHit 33 := ⟨by decide,2,5,by decide,by decide,(odd_half 16).1⟩

theorem ending (h : PowerHit n) (late : n≠33) : n%16=1 ∧ n%6435=1 := by
  obtain ⟨lo,p,_,hp,_,e⟩ := h
  obtain ⟨a,b,_⟩ := first_only hp lo late e
  exact ⟨a,b⟩

theorem signature (hp : p.Prime) (lo : 16<n) (away : n≠33)
    (e : ways n 16=2^(p^a)) :
    Rare p ∧ n ≡ 1 [MOD 205920*p] ∧
    n*((n+1)/2) ∣ 2^(p^a)-1 ∧ 2^36∣n-33 ∧ ¬2^37∣n-33 := by
  obtain ⟨s,q,r,split⟩ := first_only hp lo away e
  have hb : Stem p (p^a) := ⟨hp,a,rfl⟩
  have large := r.1
  have hit := (power_iff ..).mpr (show 16<n ∧ ∃ b, ways n 16=2^b from ⟨lo,_,e⟩)
  have later : 33<n := by have := lower_half _ _ hit;omega
  have exact_bits : 2^36∣n-33 ∧ ¬2^37∣n-33 :=
    Lift.same_halfway_branch 4 n later s hit
  refine ⟨r,?_,(frame (hb.odd (by omega)) split).2,exact_bits⟩
  have cop : Nat.Coprime 205920 p := by
    have f : 205920∣(720720:ℕ)^64 := by decide +kernel
    exact ((not_small hp (by omega)).of_dvd_right f).symm
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  exact ⟨show n%205920=1%205920 by omega,small_anchor hb split.low⟩

theorem reserved (h : PowerHit n) (away : n≠33)
    (other : Extra N 16) (also : N≠33) (same : N%16=1) : n=N :=
  Window.Slots.low_four n N h.paid other away also ((ending h away).1.trans same.symm)

theorem no_second : Set.Subsingleton {n : ℕ | PowerHit n ∧ n≠33} :=
  fun _ u _ v => reserved u.1 u.2 v.1.paid v.2 (ending v.1 v.2).1

theorem remaining (h : PowerHit n) (away : n≠33) :
    n%3=1 := by
  have z := (ending h away).2
  omega

theorem read_one (h : PowerHit n) : 3∣n ↔ n=33 := by
  by_cases eq : n=33
  · subst n;decide
  have v := remaining h eq
  omega

theorem identifies {x y : ℕ} (a : PowerHit x) (b : PowerHit y) :
    (3∣x ↔ 3∣y) ↔ x=y := by
  rw [read_one a,read_one b]
  constructor
  · intro same
    by_cases left : x=33
    · exact left.trans (same.mp left).symm
    exact @no_second x ⟨a,left⟩ y ⟨b,mt same.mpr left⟩
  rintro rfl;exact Iff.rfl

theorem count_all (s : Finset ℕ) (all : ∀ n∈s, PowerHit n) : s.card≤2 := by
  let name (n : ℕ) := decide (3∣n)
  apply le_trans (card_le_card_of_injOn name
    (show Set.MapsTo name (↑s) ↑(univ : Finset Bool) from fun _ _ => mem_univ _) ?_) (by decide)
  intro x hx y hy eq
  exact (identifies (all x hx) (all y hy)).mp (by simpa [name] using eq)

theorem exact_bit_cost :
    (∃ h : ℕ → Fin 1, ∀ x y, PowerHit x → PowerHit y → h x=h y → x=y) ↔
    ∀ n, PowerHit n → n=33 := by
  constructor
  · rintro ⟨h,hf⟩ n hit
    exact hf n 33 hit first (Subsingleton.elim ..)
  intro only
  exact ⟨fun _ => 0,fun _ _ a b _ => (only _ a).trans (only _ b).symm⟩

end Window.Signs
