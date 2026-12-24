import Hearing

/-!
# The same number of hands

For a fixed audience suppose we know both potential approval totals,
with and without the pitch, but have lost the individual pairing.
These are hypothetical totals for the same people under matched conditions.
Ordinary sequential votes need not provide this information.
-/
namespace Peaches.Hall
open Hearing

/-- The rows are the two silent votes and the columns the two pitched votes.
     Each cell counts people with one pair of potential votes. -/
structure Table where
  neither : Nat
  gain : Nat
  loss : Nat
  both : Nat

def Shows (t : Table) (size silent pitch : Nat) : Prop :=
  t.neither + t.gain + t.loss + t.both = size ∧
  t.loss + t.both = silent ∧ t.gain + t.both = pitch

def Possible (size silent pitch k : Nat) : Prop :=
  ∃ t, Shows t size silent pitch ∧ t.gain = k

def realize (t : Table) : List Audience :=
  List.replicate t.neither ⟨false,false⟩ ++
  List.replicate t.gain ⟨false,true⟩ ++
  List.replicate t.loss ⟨true,false⟩ ++
  List.replicate t.both ⟨true,true⟩

def count (f : Audience → Bool) (xs : List Audience) : Nat :=
  (xs.map (fun v => (f v).toNat)).sum

theorem realized (t : Table) (size silent pitch : Nat) (s : Shows t size silent pitch) :
    (realize t).length = size ∧ count Audience.silent (realize t) = silent ∧
    count Audience.pitch (realize t) = pitch ∧ count Won (realize t) = t.gain := by
  simp [realize, count, Won, List.sum_append, List.sum_replicate_nat]
  unfold Shows at s
  omega

variable {n c p k : Nat}

/-- Exact range. Every integer in this interval has a concrete table. -/
theorem range_iff (hc : c ≤ n) (hp : p ≤ n) :
    Possible n c p k ↔ p - c ≤ k ∧ k ≤ min p (n-c) := by
  constructor
  · rintro ⟨t, ⟨sz,base,heard⟩,eq⟩
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨⟨n-c-k,k,c+k-p,p-k⟩, ?_, rfl⟩
    simp only [Shows]
    omega

theorem at_least_one (hc : c ≤ n) (hp : p ≤ n) :
    (∀ k, Possible n c p k → 0 < k) ↔ c < p := by
  simp only [range_iff hc hp]
  constructor
  · intro all
    have := all (p-c) (by omega)
    omega
  · intro h k hk
    omega

theorem unique_count (hc : c ≤ n) (hp : p ≤ n) :
    (∀ j k, Possible n c p j → Possible n c p k → j = k) ↔
      c = 0 ∨ c = n ∨ p = 0 ∨ p = n := by
  simp only [range_iff hc hp]
  constructor
  · intro all
    have := all (p-c) (min p (n-c)) (by omega) (by omega)
    omega
  · intro ext j k hj hk
    omega

/-- If no one can turn away, the difference alone suffices. -/
theorem no_backlash {t : Table} (s : Shows t n c p) (h : t.loss = 0) :
    c ≤ p ∧ t.gain = p - c := by
  unfold Shows at s
  omega

theorem same_hands_count :
    Possible 4 2 2 0 ∧ Possible 4 2 2 1 ∧ Possible 4 2 2 2 := by
  simp only [range_iff (n := 4) (c := 2) (p := 2) (by decide) (by decide)]
  decide

theorem table_of_people (xs : List Audience) :
    Possible xs.length (count Audience.silent xs) (count Audience.pitch xs) (count Won xs) := by
  refine ⟨⟨count (fun v => !v.silent && !v.pitch) xs, count Won xs,
    count (fun v => v.silent && !v.pitch) xs, count (fun v => v.silent && v.pitch) xs⟩,
    ?_, rfl⟩
  simp only [Shows, count, Won]
  induction xs with
  | nil => decide
  | cons v vs ih =>
    obtain ⟨s,p⟩ := v
    cases s <;> cases p <;> simp only [List.map_cons, List.sum_cons, List.length_cons,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.toNat_false, Bool.toNat_true] <;> omega

theorem people_iff (hc : c ≤ n) (hp : p ≤ n) :
    (∃ xs, xs.length = n ∧ count Audience.silent xs = c ∧
      count Audience.pitch xs = p ∧ count Won xs = k) ↔
      p - c ≤ k ∧ k ≤ min p (n-c) := by
  rw [← range_iff hc hp]
  constructor
  · rintro ⟨xs,rfl,rfl,rfl,rfl⟩
    exact table_of_people xs
  · rintro ⟨t,h,rfl⟩
    exact ⟨_,realized t n c p h⟩

end Peaches.Hall
