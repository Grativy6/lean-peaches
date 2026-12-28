import OneSided
import Seeds46

namespace Window.FalseRows
open Window.K Window.Warning
open Window.Missing

def roster : List ℕ := [7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,93,134,293,355,452]

theorem exact_roster : roster.Nodup ∧ roster.length=44 ∧
    roster.toFinset=proj seeds46 9 := by decide +kernel

def admits (k w d N r : ℕ) :=
  ∃ n : ℕ, N≤n ∧ 2^d ∣ ways n k ∧ n%2^w=r

def failsAt (k w d N r y : ℕ) :=
  N≤y ∧ k<y ∧ 2^d ∣ ways y k ∧ y%2^w=r ∧ ∀ b, ways y k≠2^b

def family (k w d N r : ℕ) :=
  ∃ a b : ℕ, 0<b ∧ ∀ j : ℕ, failsAt k w d N r (a+b*j)

-- One old solution produces an entire progression of failures,
-- even if this progression must start well beyond the old solution.
theorem family_iff {k : ℕ} (hk : 0<k) (w d N r : ℕ) :
    family k w d N r ↔ admits k w d 0 r := by
  constructor
  · rintro ⟨a,b,_,h⟩
    exact ⟨_,Nat.zero_le _,(h 0).2.2.1,(h 0).2.2.2.1⟩
  · rintro ⟨n,_,p,e⟩
    refine ⟨later k (2^w) n (N+k),step k (2^w) n,step_pos k n (Nat.two_pow_pos w),?_⟩
    intro j
    have f : later k (2^w) n (N+k)+step k (2^w) n*j=later k (2^w) n (N+k+j) := by
      unfold later
      ring
    rw [f]
    obtain ⟨lo,same,_,⟨q,_,b⟩,bad⟩ := copy hk (Nat.two_pow_pos w) n (N+k+j)
    exact ⟨by omega,by omega,by rw [b];exact dvd_mul_of_dvd_left p _,same.symm.trans e,bad⟩

theorem exact46 {d : ℕ} (lo : 11≤d) (N r : ℕ) :
    admits 46 9 d N r ↔ r∈roster := by
  change (∃ n, N≤n ∧ 2^d ∣ ways n 46 ∧ n%2^9=r) ↔ _
  rw [←support_iff,at46 lo,←exact_roster.2.2,List.mem_toFinset]

theorem every46 {d : ℕ} (lo : 11≤d) (N r : ℕ) :
    family 46 9 d N r ↔ r∈roster := by
  rw [family_iff (by decide),exact46 lo]

theorem persistent (r : ℕ) :
    (∀ d N, family 46 9 d N r) ↔ r∈roster := by
  constructor
  · exact fun a => (every46 (le_refl 11) 0 r).mp (a _ _)
  · intro h d N
    apply (family_iff (by decide) _ _ _ _).mpr
    obtain ⟨n,_,p,e⟩ := (exact46 (le_max_right d 11) 0 r).mpr h
    exact ⟨n,Nat.zero_le _,dvd_trans (Nat.pow_dvd_pow 2 (le_max_left d 11)) p,e⟩

theorem genuine {n : ℕ} (h : Extra n 46) : n%512∈roster := by
  exact (exact46 (le_refl 11) 0 _).mp ⟨n,Nat.zero_le _,
    dvd_trans (Nat.pow_dvd_pow 2 (by decide : 11≤2*46)) (halfway_divides _ _ h),rfl⟩

end Window.FalseRows
