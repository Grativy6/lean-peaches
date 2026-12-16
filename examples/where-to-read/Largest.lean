import HitMenu

/-! When an exact answer can use arithmetic after the measurement,
a single hit suffices under a weaker promise than a clean preceding reading. -/
namespace PrimeWorkshop.Column
open Handle

def largest (n : ℕ) := n.primeFactors.sup id
def top (x : Case) := ∀ q, Nat.Prime q → q ∣ x.g → q ≤ x.n → q ≤ x.p
def readPrime (x : Case) (i : ℕ) :=
  0 < i ∧ i < x.n ∧ largest (reading x.n x.g i) = x.p

variable {x : Case} {i : ℕ}

theorem live {j : ℕ} (le : j ≤ x.n) : 0 < reading x.n x.g j :=
  Nat.gcd_pos_of_pos_right _ (Nat.choose_pos le)

theorem bigger {q : ℕ} (pr : q.Prime) (le : q ≤ x.n) (gt : x.p < q)
    (k : ℕ) (lo : gap x ≤ k) (hi : k ≤ x.p) : q ∣ x.n.choose k := by
  have h := x.ok.2
  unfold gap at lo
  exact (Frontier.window pr le (by omega) (show k ≤ x.n by omega)).mpr ⟨by omega,by omega⟩

theorem clear_top (pre : clear x) : top x := by
  intro q pr test le
  by_contra! gt
  have small : gap x ≤ x.p := by unfold gap;have := x.ok.2;omega
  have d : q ∣ prior x := Nat.dvd_gcd test (bigger pr le gt _ le_rfl small)
  exact pr.not_dvd_one (pre ▸ d)

theorem largest_iff (a : hit x i) :
    largest (reading x.n x.g i) = x.p ↔ top x := by
  have z := (live a.2.1.le).ne'
  have mem : x.p ∈ (reading x.n x.g i).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨x.ok.1,a.2.2,z⟩
  constructor
  · intro eq q pr test le
    by_contra! gt
    obtain ⟨lo,hi⟩ := band.mp a
    have d := bigger pr le gt i (Nat.le_of_succ_le lo) hi.le
    have qmem : q ∈ (reading x.n x.g i).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_gcd test d,z⟩
    exact gt.not_ge ((Finset.le_sup (f:=id) qmem).trans_eq eq)
  intro h
  refine Nat.le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f:=id) mem)
  intro q hq
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨test,dvd⟩ := Nat.dvd_gcd_iff.mp d
  exact h _ pr test (Frontier.bound pr a.2.1.le dvd)

theorem readable (a : hit x i) (pre : clear x) : readPrime x i :=
  ⟨a.1,a.2.1,(largest_iff a).mpr (clear_top pre)⟩

theorem read_hit (ok : readPrime x i) : hit x i := by
  have e := ok.2.2
  let f := (reading x.n x.g i).primeFactors
  have has : f.Nonempty := by
    by_contra miss
    have none := Finset.not_nonempty_iff_eq_empty.mp miss
    change f.sup id = x.p at e
    have zero : x.p = 0 := by simp [←e,none]
    exact x.ok.1.ne_zero zero
  obtain ⟨q,hq,mx⟩ := Finset.exists_mem_eq_sup f has id
  have eq : x.p = q := e.symm.trans mx
  refine ⟨ok.1,ok.2.1,?_⟩
  rw [eq]
  exact (Nat.mem_primeFactors.mp hq).2.1

theorem same_price {N b : ℕ} : price readPrime N b ↔ price hit N b := by
  constructor
  · rintro ⟨L,le,h⟩
    refine ⟨L,le,fun x cap pre => ?_⟩
    obtain ⟨j,mem,ok⟩ := h x cap pre
    exact ⟨j,mem,read_hit ok⟩
  rintro ⟨L,le,h⟩
  refine ⟨L,le,fun x cap pre => ?_⟩
  obtain ⟨j,mem,ok⟩ := h x cap pre
  exact ⟨j,mem,readable ok pre⟩

theorem read_price {N b : ℕ} (pos : 0 < N) :
    price readPrime N b ↔ Nat.primeCounting N + 1 ≤ b := same_price.trans (hit_price pos)

theorem center_decodes (pre : clear x) : readPrime x (x.n/2) :=
  readable (middle x) pre

#print axioms read_price
end PrimeWorkshop.Column
