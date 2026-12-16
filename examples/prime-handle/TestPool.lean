import Catch
import Slots

/-! A price upper certificate. Carry a possible missed prime in slot
zero and the proposed list in the remaining slots. One bit tests
whether the first label can survive while all the others disappear. -/
namespace PrimeWorkshop.Handle
open Frontier Mask

def marks (n p : ℕ) := strip p 13 13 n 1
def reach (n : ℕ) (ys : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => step n ys (reach n ys k)

theorem exact_reach (n k : ℕ) (ys : List ℕ) :
    records n k ys (reach n ys k) := by
  induction k with
  | zero => exact initial n ys
  | succ _ ih => exact advance ih

variable {ps : List ℕ} {n k j p : ℕ}

theorem alive (small : n+1 < 2^13) (le : j < ps.length)
    (pr : Nat.Prime ps[j]) (I : List ℕ) :
    j ∉ dead (ps.map (marks n)) I ↔ ps[j] ∣ value n I := by
  have mark (p : ℕ) (hp : p.Prime) (i : ℕ) :
      (marks n p).testBit i = true ↔ ¬p ∣ n.choose i := by
    rw [marks,strip_iff hp _ _ _ _ (by omega) small]
    simp
  induction I with
  | nil => simp [dead,value]
  | cons i I ih =>
    have atI := markedAt (ps.map (marks n)) 0 i (dead (ps.map (marks n)) I)
      (show j < (ps.map (marks n)).length by simpa)
    rw [zero_add,List.getElem_map,mark _ pr] at atI
    change (¬ j ∈ dead (ps.map (marks n)) (i::I)) ↔ _
    rw [dead,atI,show value n (i::I) = Nat.gcd (n.choose i) (value n I) from rfl,
      Nat.dvd_gcd_iff]
    tauto

def blind (n k : ℕ) (ps : List ℕ) (p : ℕ) :=
  (reach n ((p::ps).map (marks n)) k).testBit ((1 <<< (ps.length+1))-2)

theorem found (small : n+1 < 2^13) (pr : ∀ q ∈ ps, Nat.Prime q)
    (pp : p.Prime) {I : List ℕ} (legal : valid n k I) (hit : p ∣ value n I)
    (miss : ∀ q ∈ ps, ¬q ∣ value n I) : blind n k ps p = true := by
  let ys := (p::ps).map (marks n)
  have len : ys.length = ps.length + 1 := by simp [ys]
  have zero : 0 ∉ dead ys I :=
    (alive (ps:=p::ps) (j:=0) small (by simp) pp I).mpr hit
  have eq : insert 0 (dead ys I) = Finset.range (ps.length+1) := by
    ext i
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl|h)
      · simp
      rw [←len]
      exact bounded ys I h
    intro mem
    cases i with
    | zero => exact .inl rfl
    | succ j =>
      have lt : j < ps.length := by simpa using mem
      have lo : j+1 < (p::ps).length := by simpa
      have prime : Nat.Prime ((p::ps)[j+1]) := by
        rw [List.getElem_cons_succ]
        exact pr _ (List.getElem_mem _)
      right
      by_contra ok
      have h := (alive small lo prime I).mp ok
      rw [List.getElem_cons_succ] at h
      exact miss _ (List.getElem_mem _) h
  have code := congrArg encode eq
  rw [sum_insert zero,interval,pow_zero] at code
  have read := (exact_reach n k ys _ (bounded ys I)).mpr ⟨I,legal,rfl⟩
  rw [holds,show encode (dead ys I) = 2^(ps.length+1)-2 by omega] at read
  rw [blind,oneShift]
  exact read

def check (n k : ℕ) (pool ps : List ℕ) :=
  pool.all fun p => ps.contains p || !blind n k ps p

theorem sound {pool : List ℕ} (small : n+1 < 2^13)
    (red : reduction n pool.toFinset) (pr : ∀ q ∈ ps, Nat.Prime q)
    (ok : check n k pool ps = true) : serves n k ps.toFinset := by
  intro I legal ne
  obtain ⟨r,prime,dvd⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨p,mem,pp,map⟩ := red r prime
  have hit : p ∣ value n I :=
    (common ..).mpr fun i h => map _ (legal.2 i h) ((common ..).mp dvd i h)
  by_contra! fail
  have miss : ∀ q ∈ ps, ¬q ∣ value n I :=
    fun q h => fail q (List.mem_toFinset.mpr h) (pr _ h)
  have absent : p ∉ ps := fun h => miss p h hit
  have contrad := List.all_eq_true.mp ok p (List.mem_toFinset.mp mem)
  simp [absent,found small pr pp legal hit miss] at contrad

end PrimeWorkshop.Handle
