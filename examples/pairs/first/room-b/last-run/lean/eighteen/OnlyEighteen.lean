import OldEighteen
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- These are the only old powers below the first step of a tight positive period. -/
def seed (r : ℕ) := if r=32 then 33 else r

theorem small_power (h : original r) : ways (seed r) 16=2^r := by
  rcases h with low|rfl
  · rw [seed,ite_eq_right (by omega)]
    exact saturated _ _ low
  exact (odd_half 16).1

theorem visible (h : original (b%m)) : Observed 16 m b := by
  refine ⟨seed (b%m),?_⟩
  intro q _ _ cycle
  rw [small_power h]
  exact (shift cycle b).symm

theorem screen_iff (good : Tight m) :
    Observed 16 m b ↔ b%m≤16 ∨ b%m=32 :=
  ⟨good b,visible⟩

theorem exact_residues (good : Tight m) (size : 32<m) :
    (∃ n b, ways n 16=2^b ∧ b%m=r) ↔ original r := by
  constructor
  · rintro ⟨n,b,e,rfl⟩
    exact actual good e
  intro h
  exact ⟨_,_,small_power h,Nat.mod_eq_of_lt (by unfold original at h;omega)⟩

theorem list_of_residues (good : Tight m) (size : 32<m) :
    {r | ∃ n b, ways n 16=2^b ∧ b%m=r} = ↑(insert 32 (range 17) : Finset ℕ) := by
  ext i
  rw [Set.mem_ofPred_eq,exact_residues good size,original,mem_coe,mem_insert,mem_range]
  omega

theorem all_rows (eq : ways n 16=2^b) :
    b%144403552893600≤16 ∨ b%144403552893600=32 :=
  actual stage8 eq

theorem ordinary (eq : (∑ j∈range 17,n.choose j)=2^b) :
    b%144403552893600≤16 ∨ b%144403552893600=32 := by
  exact all_rows (n:=n) ((Window.Center.standard_count n 16).trans eq)

theorem small_period (eq : ways n 16=2^b) : b%720720≤16 ∨ b%720720=32 :=
  actual anchor eq

theorem later (good : Tight m) (hi : 33<n) (eq : ways n 16=2^b) : m≤b := by
  have s := Lift.strict_runs 16 n 33 (by decide) hi
  rw [eq,show ways 33 16=2^32 from (odd_half 16).1] at s
  have step := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp s
  have info := actual good eq
  by_contra! lt
  rw [Nat.mod_eq_of_lt lt,original] at info
  omega

theorem width_eq (eq : ways n 16=2^b) : width (size n 16 false)=b := by
  have t := no_violation_possible b b le_rfl
  rw [t.1] at t
  simpa only [size,eq,Bool.false_eq_true,false_and,ite_false] using t.2

theorem prices (h : Extra n 16) (late : n≠33) :
    let w := width (size n 16 false)
    144403552893600 ≤ w ∧ (w%144403552893600 ≤ 16 ∨ w%144403552893600=32) ∧
    width (size n 16 true)=w+1 := by
  obtain ⟨_,b,eq⟩ := (power_iff ..).mp h
  have low : 33<n := by have := lower_half _ _ h;omega
  have v := width_eq eq
  exact ⟨(later stage8 low eq).trans v.ge,v.symm ▸ all_rows eq,h⟩

end Window.Exponents
