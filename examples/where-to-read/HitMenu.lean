import ReadRule
import Mathlib.NumberTheory.PrimeCounting

/-! A menu that can hit the prime in every row. The distinct
blocks start at one and at each prime, including the last such prime. -/
namespace PrimeWorkshop.Column
open Handle

theorem exists_after (s : ℕ) : ∃ p : ℕ, s < p ∧ p.Prime :=
  Nat.exists_infinite_primes (s+1)

def next (s : ℕ) := Nat.find (exists_after s)

theorem after (s : ℕ) : s < next s ∧ (next s).Prime :=
  Nat.find_spec (exists_after s)

theorem soon {s p : ℕ} (sm : s < p) (pr : p.Prime) : next s ≤ p :=
  Nat.find_min' (exists_after s) ⟨sm,pr⟩

def starts (N : ℕ) := insert 1 (Nat.primesLE N)
def last (s : ℕ) := next s - 1
def anchor (s : ℕ) := (starts s).max' ⟨1,Finset.mem_insert_self ..⟩
def menu (N : ℕ) := (starts N).image last

variable {N s b : ℕ}

theorem count (N : ℕ) : (starts N).card = Nat.primeCounting N + 1 := by
  have out : 1 ∉ Nat.primesLE N := by simp [Nat.mem_primesLE,Nat.not_prime_one]
  rw [starts,Finset.card_insert_of_notMem out,Nat.primesLE_card_eq_primeCounting]

theorem member (lo : 0 < N) (mem : s ∈ starts N) : 0 < s ∧ s ≤ N := by
  rw [starts,Finset.mem_insert,Nat.mem_primesLE] at mem
  rcases mem with rfl|⟨le,p⟩
  · exact ⟨Nat.one_pos,lo⟩
  exact ⟨p.pos,le⟩

theorem pick (x : Case) : hit x (last (ask x)) := by
  have hi := soon (s:=ask x) x.ok.2.2 x.ok.1
  have lo := (after (ask x)).1
  rw [band,last]
  omega

theorem anchor_next (pos : 0 < s) : next (anchor s) = next s := by
  have mem : anchor s ∈ starts s := Finset.max'_mem ..
  have le := (member pos mem).2
  have atS := after s
  have atA := after (anchor s)
  have lt : s < next (anchor s) := by
    by_contra! bad
    have q : next (anchor s) ∈ starts s :=
      Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨bad,atA.2⟩)
    exact atA.1.not_ge (Finset.le_max' _ _ q)
  exact le_antisymm (soon (le.trans_lt atS.1) atS.2) (soon lt atA.2)

/-- The upper bound only needs the first index, with no upper bound
on the row and no requirement that the preceding reading was one. -/
theorem pick_mem (x : Case) (cap : ask x ≤ N) : last (ask x) ∈ menu N := by
  have h := Finset.max'_mem (starts (ask x)) ⟨1,Finset.mem_insert_self ..⟩
  change anchor (ask x) ∈ starts (ask x) at h
  have le : starts (ask x) ⊆ starts N :=
    Finset.insert_subset_insert 1 (Nat.primesLE_mono cap)
  exact Finset.mem_image.mpr ⟨_,le h,congrArg (· - 1) (anchor_next (query_first x).1.1)⟩

def tight (s : ℕ) (pos : 0 < s) : Case where
  n := next s+(s-1)
  p := next s
  g := next s
  ok := ⟨(after s).2,by omega,by have := (after s).1;omega⟩
  hit := dvd_refl _

theorem tight_ask (pos : 0 < s) : ask (tight s pos) = s := by
  simp [ask,gap,tight,Nat.sub_add_cancel pos]

theorem tight_clear (pos : 0 < s) : clear (tight s pos) := by
  let x := tight s pos
  have same : x.g = x.p := rfl
  change Nat.gcd x.g (x.n.choose (x.n-x.p)) = 1
  rw [same]
  exact (x.ok.1.coprime_iff_not_dvd.mpr (edge x.ok).1).gcd_eq_one

theorem different {s t u v : ℕ} (lt : s < t) (pos : 0 < s) (mt : t ∈ starts N)
    (left : s ≤ u ∧ u < next s) (right : t ≤ v ∧ v < next t) : u < v := by
  have prime := (Nat.mem_primesLE.mp
    ((Finset.mem_insert.mp mt).resolve_left (by omega))).2
  exact left.2.trans_le ((soon lt prime).trans right.1)

theorem hits_needed (lo : 0 < N) {L : Finset ℕ} (valid : covers hit N L) :
    Nat.primeCounting N + 1 ≤ L.card := by
  have sel (j : ℕ) : ∃ i, j ∈ starts N → i ∈ L ∧ j ≤ i ∧ i < next j := by
    by_cases m : j ∈ starts N
    · obtain ⟨pos,le⟩ := member lo m
      obtain ⟨i,h,ok⟩ := valid (tight j pos) (by rwa [tight_ask]) (tight_clear pos)
      rw [band,tight_ask] at ok
      exact ⟨i,fun _ => ⟨h,ok⟩⟩
    exact ⟨0,fun h => (m h).elim⟩
  choose f hf using sel
  rw [←count]
  refine Finset.card_le_card_of_injOn f (fun i h => (hf i h).1) ?_
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt|e|gt
  · exact ((different lt (member lo hi).1 hj (hf i hi).2 (hf j hj).2).ne eq).elim
  · exact e
  exact ((different gt (member lo hj).1 hi (hf j hj).2 (hf i hi).2).ne eq.symm).elim

theorem hit_price (lo : 0 < N) :
    price hit N b ↔ Nat.primeCounting N + 1 ≤ b := by
  constructor
  · rintro ⟨L,le,h⟩
    exact (hits_needed lo h).trans le
  intro le
  rw [←count] at le
  exact ⟨menu N,Finset.card_image_le.trans le,fun x cap _ => ⟨_,pick_mem x cap,pick x⟩⟩

#print axioms hit_price
end PrimeWorkshop.Column
