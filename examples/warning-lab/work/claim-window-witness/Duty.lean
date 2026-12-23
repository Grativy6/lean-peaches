import LongRuns
namespace Window.Witness
open Window.K Window.Warning Window.Slots Window.Samples Window.Difference Window.Block
open Finset

theorem identified {i j u : ℕ} (idx : i<16) (h : Spotted i j u) :
    (candidate i j u)%16=i ∧ (candidate i j u).log2=u ∧ strong (candidate i j u) := by
  obtain ⟨_,le,n,same,rfl,s⟩ := (spotted_iff idx).mp h
  have := s.1
  have e := ((run_iff (m:=4) (j:=j) (L:=9*n.log2+3) (by omega : n≠0) le (by omega)).mp s.2).2
  change candidate (n%16) j n.log2=n at e
  rw [same] at e
  rw [e]
  exact ⟨same,rfl,s⟩

-- A finite observation of the rare pattern reduces the entire
-- branch to one ordinary count test in addition to the halfway rule.
theorem classification {i j u : ℕ} (idx : i<16) (h : Spotted i j u)
    (y : ℕ) (same : y%16=i) :
    Extra y 16 ↔ y=33 ∨
      (y=candidate i j u ∧ ways (candidate i j u) 16=2^(ways (candidate i j u) 16).log2) := by
  obtain ⟨e,_,s⟩ := identified idx h
  constructor
  · intro hit
    by_cases yes : y=33
    · exact Or.inl yes
    have eq := lone (every_extra hit yes) s (same.trans e.symm)
    obtain ⟨_,b,be⟩ := (power_iff _ _).mp hit
    refine Or.inr ⟨eq,?_⟩
    rw [←eq,be,Nat.log2_two_pow]
  · rintro (rfl|⟨rfl,eq⟩)
    · exact halfway 16
    · exact (power_iff _ _).mpr ⟨s.1,_,eq⟩

-- Outside at most seventeen rows the count after stripping twos
-- is provably large. No assumption on the supply of extra hits.
theorem remaining {n d w : ℕ} (paid : 16<n) (other : n≠33) (light : ¬strong n)
    (repr : ways n 16=2^d*w) : 2^(6*n.log2-96)<w := by
  have few : d<10*n.log2 := by
    by_contra! many
    exact light ⟨paid,dvd_trans (Nat.pow_dvd_pow 2 many) ⟨w,repr⟩⟩
  have pos : 0<w := by
    have := positive n 16
    by_contra! le
    rw [repr,Nat.eq_zero_of_le_zero le,mul_zero] at this
    contradiction
  by_cases small : 6*n.log2≤96
  · rw [Nat.sub_eq_zero_of_le small,pow_zero]
    have ne : w≠1 := by
      intro h
      rw [h,mul_one] at repr
      exact light (every_extra ((power_iff _ _).mpr ⟨paid,d,repr⟩) other)
    omega
  have big : 32≤n := le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤n.log2))
    (Nat.log2_self_le (by omega : n≠0))
  have g := (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : n≠0)) 16).trans
    (growth n 16 big)
  rw [←Nat.pow_mul,repr,←Nat.mul_assoc,←Nat.pow_add] at g
  change 2^(n.log2*16) ≤ 2^(96+d)*w at g
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(96+d))
  rw [←Nat.pow_add]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) g

def smallPart (n : ℕ) :=
  16<n ∧ ∃ d w : ℕ, ways n 16=2^d*w ∧ w≤2^(6*n.log2-96)

theorem unusual (s : Finset ℕ) (claims : ∀ n∈s, smallPart n) : s.card≤17 := by
  apply all_places
  intro n mem
  obtain ⟨paid,d,w,e,le⟩ := claims _ mem
  by_cases eq : n=33
  · exact Or.inl (eq.symm ▸ halfway 16)
  · exact Or.inr (by_contra fun bad => le.not_gt (remaining paid eq bad e))

theorem usual : Set.Finite {n | smallPart n} ∧ {n | smallPart n}.ncard ≤ 17 := by
  have h : Set.Finite {n | smallPart n} := by
    by_contra bad
    obtain ⟨s,sub,c⟩ := Set.Infinite.exists_subset_card_eq bad 18
    have := unusual s (fun _ mem => sub mem)
    omega
  exact ⟨h,by rw [Set.ncard_eq_toFinset_card _ h];exact unusual _ fun _ mem => h.mem_toFinset.mp mem⟩

end Window.Witness
