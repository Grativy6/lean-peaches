import Outcomes
namespace Window.Amp
open Window.K Window.Warning

theorem ambiguous_iff {k n : ℕ} (hk : 0<k) (far : 2*k≤n) (a : ℕ) :
    Ambiguous k n a ↔ 1<options k n a (ways n k) := by
  obtain ⟨rank,inj⟩ := actual_states hk far a
  constructor
  · rintro ⟨x,b,c,ne⟩
    obtain ⟨i,l,hi⟩ := (rank x).mp ⟨b,c⟩
    obtain ⟨j,u,hj⟩ := (rank (ways n k)).mp ⟨true_near _ _ hk far,honest _ _ _ (by omega)⟩
    have diff : i≠j := fun e => ne (hi.symm.trans ((congrArg _ e).trans hj))
    omega
  · intro more
    let f := atRank k n a (ways n k)
    have give (i : ℕ) (le : i < options k n a (ways n k)) :
        Near k n (f i) ∧ Agrees k n (f i) a :=
      (rank _).mpr ⟨i,le,rfl⟩
    by_cases x : f 0=ways n k
    · have q := give 1 more
      exact ⟨_,q.1,q.2,fun y => Nat.one_ne_zero (inj (y.trans x.symm))⟩
    · have q := give 0 (by omega)
      exact ⟨_,q.1,q.2,x⟩

def probe (k mult n : ℕ) := decide ((n-k)*(n+1-2*k)*k.factorial <
  k*((List.range (k+1)).map fun i => Nat.gcd (n-i) mult).prod)

def clearHere (k n : ℕ) := decide (options k n 0 (along n k).2 ≤ 1)

def hard (k s len : ℕ) := (List.range' s len).filter (probe k (L k))
def exceptions (k s len : ℕ) := (hard k s len).filter (clearHere k)

theorem probe_iff {k n : ℕ} (pos : 0<k) (far : 3*k<n) :
    probe k (L k) n=true ↔ ¬ Fixed k n 0 := by
  have h : imprint k n = ((List.range (k+1)).map fun i => Nat.gcd (n-i) (L k)).prod := by
    rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range]
    rfl
  rw [probe,decide_eq_true_eq,fixed_iff pos (by omega),arithmetic_price pos far,one_mul,h,
    gap,not_le]

theorem clearHere_iff {k n : ℕ} (pos : 0<k) (far : 3*k<n) :
    clearHere k n=true ↔ ¬ Ambiguous k n 0 := by
  rw [clearHere,decide_eq_true_eq,ambiguous_iff pos (by omega),along_count,not_lt]

theorem hard_exact {k z : ℕ} (pos : 0<k) (start : 3*k<z)
    (tail : ∀ n, z≤n → Fixed k n 0) (n : ℕ) :
    n∈hard k (3*k+1) (z-(3*k+1)) ↔ 3*k<n ∧ ¬ Fixed k n 0 := by
  rw [hard,List.mem_filter,List.mem_range'_1]
  constructor
  · rintro ⟨⟨l,_⟩,h⟩
    exact ⟨l,(probe_iff pos l).mp h⟩
  · rintro ⟨l,b⟩
    have t := lt_of_not_ge fun h => b (tail _ h)
    exact ⟨⟨l,by omega⟩,(probe_iff pos l).mpr b⟩

theorem hard_order (k s len : ℕ) : (hard k s len).Nodup :=
  (List.nodup_range' 1).filter _

theorem hard_parts (k s t u : ℕ) :
    hard k s (t+u) = hard k s t ++ hard k (s+t) u := by
  rw [hard,←List.range'_append_1,List.filter_append]
  rfl

theorem exception_parts (k s t u : ℕ) :
    exceptions k s (t+u)=exceptions k s t ++ exceptions k (s+t) u := by
  rw [exceptions,hard_parts,List.filter_append]
  rfl

end Window.Amp
