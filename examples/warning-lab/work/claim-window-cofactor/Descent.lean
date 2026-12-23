import Anchor
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

def gap (x y : ℕ) := x-y+(y-x)

/-- A finite set. Exact matches contribute the empty prime list. -/
def exceptions (k a : ℕ) :=
  (cap k a).divisors.biUnion (fun c => (gap (ways c k) (2^a)).primeFactors)

theorem divisibility : x ≡ y [MOD p] ↔ p ∣ gap x y := by
  rcases le_total x y with l|l
  · rw [gap,Nat.sub_eq_zero_of_le l,zero_add,Nat.modEq_iff_dvd' l]
  rw [gap,Nat.sub_eq_zero_of_le l,add_zero]
  exact Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' l)

theorem at_prime (hp : p.Prime) (ha : 0<a) (dv : c∣cap k a)
    (eq : ways c k ≡ 2^a [MOD p]) :
    Land k a c ∨ p∈exceptions k a := by
  by_cases yes : ways c k=2^a
  · exact Or.inl yes
  exact Or.inr (mem_biUnion.mpr ⟨c,Nat.mem_divisors.mpr ⟨dv,(cap_pos ha _).ne'⟩,
    Nat.mem_primeFactors.mpr ⟨hp,divisibility.mp eq,by unfold gap;omega⟩⟩)

theorem probe_iff (hp : p.Prime) (ha : 0<a) :
    Probe k a p ↔ (∃ c, Land k a c) ∨ p∈exceptions k a := by
  constructor
  · rintro ⟨c,g,t⟩
    exact (at_prime hp ha g t).imp_left fun h => ⟨c,h⟩
  rintro (⟨c,h⟩|mem)
  · exact any_test h _
  obtain ⟨c,d,e⟩ := mem_biUnion.mp mem
  exact ⟨c,(Nat.mem_divisors.mp d).1,divisibility.mpr (Nat.mem_primeFactors.mp e).2.1⟩

theorem unlimited (ha : 0<a) :
    (∀ B : ℕ, ∃ p, B<p ∧ p.Prime ∧ Probe k a p) ↔ ∃ c, Land k a c := by
  constructor
  · intro h
    obtain ⟨p,g,hp,q⟩ := h ((exceptions k a).sup id)
    exact ((probe_iff hp ha).mp q).resolve_right fun mem => g.not_ge (le_sup (f:=id) mem)
  rintro ⟨c,land⟩ B
  obtain ⟨p,big,prime⟩ := Nat.exists_infinite_primes (B+1)
  exact ⟨p,big,prime,any_test land p⟩

theorem descent (hp : p.Prime) (hi : k<p) (ha : 0<a) (he : 0<e)
    (eq : ways n k=2^(a*p^e)) (clear : p∉exceptions k a) :
    ∃ c<n, Land k a c ∧ (c=a ∧ c≤k ∨ Extra c k) := by
  obtain ⟨c,land⟩ := ((probe_iff hp ha).mp (probe hp hi eq)).resolve_right clear
  have lt : c<n := by
    by_contra! bad
    have step := ways_mono_runs k n c bad
    rw [eq,land] at step
    have large := lt_mul_of_one_lt_right ha (Nat.one_lt_pow he.ne' hp.one_lt)
    exact (Nat.pow_lt_pow_right (by decide : 1<2) large).not_ge step
  refine ⟨c,lt,land,?_⟩
  rcases le_or_gt c k with small|big
  · exact Or.inl ⟨Nat.pow_right_injective (by decide : 1<2)
      ((saturated c k small).symm.trans land),small⟩
  exact Or.inr ((power_iff ..).mpr ⟨big,a,land⟩)

theorem exception_size (ha : 0<a) (bad : p∈exceptions k a) :
    p≤max (2^a) (ways (cap k a) k) := by
  obtain ⟨c,g,h⟩ := mem_biUnion.mp bad
  have t := Nat.mem_primeFactors.mp h
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero t.2.2) t.2.1
  have mon := ways_mono_runs k c _ (Nat.le_of_dvd (cap_pos ha k) (Nat.mem_divisors.mp g).1)
  apply le_trans le
  rcases le_total (ways c k) (2^a) with x|x
  · exact le_trans (by rw [gap,Nat.sub_eq_zero_of_le x,zero_add];exact Nat.sub_le .. : gap (ways c k) (2^a)≤2^a) (le_max_left ..)
  exact le_trans (by rw [gap,Nat.sub_eq_zero_of_le x,add_zero];exact Nat.sub_le .. : gap (ways c k) (2^a)≤ways c k) (mon.trans (le_max_right ..))

theorem first_later (hp : p.Prime) (hi : k<p) (large : k<a) (he : 0<e)
    (eq : ways n k=2^(a*p^e))
    (first : ∀ c<n, Extra c k → c=2*k+1) :
    a=2*k ∨ p∈exceptions k a := by
  by_cases bad : p∈exceptions k a
  · exact Or.inr bad
  obtain ⟨c,l,land,what⟩ := descent hp hi (by omega) he eq bad
  have hit := what.resolve_left (by omega)
  exact Or.inl (Nat.pow_right_injective (by decide : 1<2)
    (land.symm.trans (by rw [first c l hit];exact (odd_half k).1)))

theorem jump_gap (hp : p.Prime) (hi : k<p) (large : k<a) (mid : a<2*k) (he : 0<e)
    (eq : ways n k=2^(a*p^e)) : p∈exceptions k a := by
  by_contra good
  obtain ⟨c,_,land,what⟩ := descent hp hi (by omega) he eq good
  have hit := what.resolve_left (by omega)
  have b := ways_mono_runs k _ c (lower_half _ _ hit)
  rw [(odd_half k).1,land] at b
  exact (Nat.pow_lt_pow_right (by decide : 1<2) mid).not_ge b

end Window.Cofactor
