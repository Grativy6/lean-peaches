import Largest

/-! A selector sends one address to the measuring desk. A separate
reader gets only the integer returned by that desk. Can a miss help? -/
namespace PrimeWorkshop.Column
open Handle

def works (decode : ℕ → ℕ) (x : Case) (i : ℕ) :=
  0 < i ∧ i < x.n ∧ decode (reading x.n x.g i) = x.p

def blind (N b : ℕ) := ∃ decode, price (works decode) N b

variable {N s i t j : ℕ} {L : Finset ℕ} {dec : ℕ → ℕ}

theorem one_or_hit (pos : 0 < s) (good : works dec (tight s pos) i) :
    dec 1 = next s ∨ (s ≤ i ∧ i < next s) := by
  let x := tight s pos
  have dvd : reading x.n x.g i ∣ x.p := Nat.gcd_dvd_left ..
  rcases x.ok.1.eq_one_or_self_of_dvd _ dvd with eq|eq
  · left
    have h : dec (reading x.n x.g i) = x.p := good.2.2
    rw [eq] at h
    exact h
  right
  have a : hit x i := ⟨good.1,good.2.1,dvd_of_eq eq.symm⟩
  have b := band.mp a
  rw [show ask x = s from tight_ask pos] at b
  exact b

def fits (dec : ℕ → ℕ) (s i : ℕ) :=
  (i = 0 ∧ dec 1 = next s) ∨ (s ≤ i ∧ i < next s)

/-- Apart from one possible exceptional target at output 1, the tests
on tight rows must occupy disjoint bands. -/
theorem separated (lt : s < t) (pos : 0 < s) (mem : t ∈ starts N)
    (a : fits dec s i) (b : fits dec t j) : i ≠ j := by
  have prime := (Nat.mem_primesLE.mp
    ((Finset.mem_insert.mp mem).resolve_left (by omega))).2
  have l := soon lt prime
  have h := (after t).1
  unfold fits at a b
  omega

theorem blind_lower (pos : 0 < N) (cover : covers (works dec) N L) :
    Nat.primeCounting N ≤ L.card := by
  have selectAddr (s : ℕ) : ∃ i, s ∈ starts N → i ∈ insert 0 L ∧ fits dec s i := by
    by_cases mem : s ∈ starts N
    · obtain ⟨lo,hi⟩ := member pos mem
      obtain ⟨i,h,ok⟩ := cover (tight s lo) (by rwa [tight_ask]) (tight_clear lo)
      rcases one_or_hit lo ok with e|win
      · exact ⟨0,fun _ => ⟨Finset.mem_insert_self ..,.inl ⟨rfl,e⟩⟩⟩
      exact ⟨i,fun _ => ⟨Finset.mem_insert_of_mem h,.inr win⟩⟩
    exact ⟨0,fun h => (mem h).elim⟩
  choose f hf using selectAddr
  have bound : (starts N).card ≤ (insert 0 L).card := by
    refine Finset.card_le_card_of_injOn f (fun _ h => (hf _ h).1) ?_
    intro i hi j hj e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (separated lt (member pos hi).1 hj (hf i hi).2 (hf j hj).2 e).elim
    · exact eq
    exact (separated gt (member pos hj).1 hi (hf j hj).2 (hf i hi).2 e.symm).elim
  rw [count] at bound
  exact Nat.le_of_succ_le_succ (bound.trans (Finset.card_insert_le ..))

def exceptOne (p r : ℕ) := if r = 1 then p else largest r

theorem ordinary {x : Case} {p : ℕ} (pre : clear x) (ok : hit x i) :
    works (exceptOne p) x i := by
  have ne : reading x.n x.g i ≠ 1 := fun eq => x.ok.1.not_dvd_one (eq ▸ ok.2.2)
  exact ⟨ok.1,ok.2.1,by rw [exceptOne,ite_eq_right ne];exact (readable ok pre).2.2⟩

end PrimeWorkshop.Column
