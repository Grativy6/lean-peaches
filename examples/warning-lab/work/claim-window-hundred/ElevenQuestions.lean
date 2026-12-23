import CofactorCost
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}


/-- The observation contract includes the small, saturated powers. -/
def labelLaw (m : ℕ) (same : ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃x y⦄, Observed 16 m x → Observed 16 m y → same x y → x%m=y%m

def Fixed (m : ℕ) (S : Finset ℕ) :=
  labelLaw m fun x y => ∀ d∈S, d∣x ↔ d∣y

def eleven : Finset ℕ := {2,3,4,5,7,8,9,11,13,16,32}
def codeBase : ℕ := 1441440

theorem prices :
    eleven.card=11 ∧ eleven.lcm id=codeBase ∧ codeBase∣ceiling := by decide +kernel

theorem distinct_answers :
    ∀ i∈tags, ∀ j∈tags, (∀ d∈eleven, d∣i ↔ d∣j) → i=j := by decide +kernel

theorem enough_fixed (good : Tight m) (fits : codeBase ∣ m) : Fixed m eleven := by
  intro x y u v same
  apply distinct_answers _ (in_tags.mpr (good _ u)) _ (in_tags.mpr (good _ v))
  intro d hd
  have dv : d∣m :=
    dvd_trans (Finset.dvd_lcm (f:=id) hd) (prices.2.1.symm ▸ fits : eleven.lcm id ∣ m)
  exact (Nat.dvd_mod_iff dv).trans ((same d hd).trans (Nat.dvd_mod_iff dv).symm)

theorem tiny_labels (big : 32<m) (val : r∈tags) :
    Observed 16 m r ∧ r%m=r := by
  have small : r<m := by rcases in_tags.mp val with h|h <;> omega
  have rem := Nat.mod_eq_of_lt small
  exact ⟨visible (by rw [rem]; exact in_tags.mp val), rem⟩

/-- Only p^(j+1) itself separates these two labels by divisibility. -/
theorem only_test (prime : p.Prime) (neq : d≠p^(j+1)) :
    d∣p^j ↔ d∣p^(j+1) := by
  constructor
  · exact fun h => dvd_trans h (pow_dvd_pow p (Nat.le_succ j))
  intro h
  obtain ⟨i,le,rfl⟩ := (Nat.dvd_prime_pow prime).mp h
  exact pow_dvd_pow p (by by_contra bad; exact neq (congrArg (p^·) (show i=j+1 by omega)))

theorem neighbours : ∀ d∈eleven, ∃ p∈range 14, ∃ j∈range 5,
    p.Prime ∧ d=p^(j+1) ∧ p^j∈tags ∧ d∈tags ∧ p^j≠d := by decide +kernel

theorem compulsory (big : 32<m) {S : Finset ℕ} (ok : Fixed m S) : eleven ⊆ S := by
  intro d hd
  obtain ⟨p,_,j,_,hp,eq,u,v,ne⟩ := neighbours _ hd
  subst d
  obtain ⟨a,aa⟩ := tiny_labels big u
  obtain ⟨b,bb⟩ := tiny_labels big v
  by_contra miss
  apply ne
  exact aa.symm.trans ((ok a b (fun t ht => only_test hp
    (fun h => miss (h ▸ ht)))).trans bb)

theorem fixed_price : IsLeast {z | ∃ S, Fixed ceiling S ∧ S.card=z} 11 := by
  refine ⟨⟨eleven,enough_fixed proved prices.2.2,prices.1⟩,?_⟩
  rintro z ⟨S,ok,rfl⟩
  rw [←prices.1]
  exact card_le_card (compulsory (by decide : 32<ceiling) ok)

def ByGcd (m d : ℕ) := labelLaw m fun x y => x.gcd d=y.gcd d

theorem gcd_price {D : ℕ} (good : Tight m) (big : 32<m) (fits : codeBase∣m) :
    ByGcd m D ↔ codeBase∣D := by
  constructor
  · intro ok
    rw [←prices.2.1]
    apply Finset.lcm_dvd
    intro d hd
    change d∣D
    obtain ⟨p,_,j,_,hp,eq,u,v,ne⟩ := neighbours _ hd
    subst d
    obtain ⟨a,aa⟩ := tiny_labels big u
    obtain ⟨b,bb⟩ := tiny_labels big v
    by_contra miss
    have aux : ∀ x, x∣(p^j).gcd D ↔ x∣(p^(j+1)).gcd D := by
      intro x
      rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
      by_cases h : x∣D
      · exact and_congr (only_test hp (fun e => miss (e ▸ h))) Iff.rfl
      simp only [h,and_false]
    have same := Nat.dvd_antisymm ((aux _).mp (dvd_refl _)) ((aux _).mpr (dvd_refl _))
    exact ne (aa.symm.trans ((ok a b same).trans bb))
  intro div x y u v eq
  apply enough_fixed good fits u v
  intro d hd
  have dd : d∣D := dvd_trans (Finset.dvd_lcm (f:=id) hd)
    (prices.2.1.symm ▸ div : eleven.lcm id∣D)
  have test := congrArg (fun a => d∣a) eq
  simpa only [Nat.dvd_gcd_iff,dd,and_true] using (iff_of_eq test)

end Window.Hundred
