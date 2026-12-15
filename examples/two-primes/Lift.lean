import Delay

/-! Same seven remainder triples and the same two possible requests.
Move particular representatives by whole multiples of 7·11·19.
The travel distances do not factor through those observations. -/
namespace PrimeWorkshop.Waiting
open Triangle TwoVisits CleanPeaches.FirstDifferent

def size (k : ℕ) := 30+1463*k
def signal (n : ℕ) := (allowed n, raw n, answer n, packet false n, packet true n)

theorem lift_signal (i j : ℕ) (h : i ≡ j [MOD 1463]) : signal i = signal j := by
  have a : i ≡ j [MOD 7] := h.of_dvd (by decide)
  have b : i ≡ j [MOD 11] := h.of_dvd (by decide)
  have c : i ≡ j [MOD 19] := h.of_dvd (by decide)
  have r : raw i = raw j := Prod.ext (a.pow 2) (Prod.ext (b.pow 2) (c.pow 2))
  have s : answer i = answer j := by
    unfold answer square
    rw [show i%7=j%7 from a, show i%11=j%11 from b, show i%19=j%19 from c]
  have ok : allowed i = allowed j := by
    unfold allowed
    rw [show i%7=j%7 from a, show i%11=j%11 from b, show i%19=j%19 from c]
  simp only [signal,packet,r,s,ok]

/-- The seven-stop alphabet is a selected roster. It is not an expanded
initial interval. The two request schedules coincide here. -/
theorem observations (k : ℕ) (g : Bool) :
    (locations (size k) g).map signal = (locations 30 g).map signal := by
  have a : signal (3*size k+4) = signal 94 := lift_signal _ _ (by unfold size Nat.ModEq;omega)
  have b : signal (size k+10) = signal 40 := lift_signal _ _ (by unfold size Nat.ModEq;omega)
  have c : signal (size k+11) = signal 41 := lift_signal _ _ (by unfold size Nat.ModEq;omega)
  have t : signal (size k+22) = signal 52 := lift_signal _ _ (by unfold size Nat.ModEq;omega)
  have f : signal (3*size k) = signal 90 := lift_signal _ _ (by unfold size Nat.ModEq;omega)
  cases g <;> simp [locations,a,b,c,t,f]

theorem base :
    pool.filter (fun i => answer i == (false,false,false) && packet false i == some false)
      = locations 30 true ∧
    pool.filter (fun i => answer i == (false,false,false) && packet false i == none)
      = locations 30 false ∧
    ∀ i ∈ pool, answer i = (false,false,false) → packet false i = packet true i := by
  decide +kernel

theorem complete_roster (k : ℕ) (g : Bool) {i : ℕ} (hi : i ∈ locations (size k) g) :
    allowed i ∧ answer i = (false,false,false) ∧
    packet false i = (if g then some false else none) ∧ packet true i = packet false i := by
  have mem := List.mem_map_of_mem (f:=signal) hi
  rw [observations] at mem
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
  have known : ∀ b : Bool, ∀ x ∈ locations 30 b, allowed x ∧ answer x = (false,false,false) ∧
      packet false x = (if b then some false else none) ∧ packet true x = packet false x := by decide +kernel
  simp only [signal,Prod.mk.injEq] at eq
  rw [←eq.1,←eq.2.2.1,←eq.2.2.2.1,←eq.2.2.2.2]
  exact known g j hj

theorem first_failure (k n : ℕ) :
    (∀ w : List Bool, w.length ≤ n →
      Equivalent (fare (size k) w) id (locations (size k) false) (pair (size k))) ↔
    n < 54+2926*k := by
  rw [horizon _ (by unfold size;omega)]
  unfold size
  omega

theorem no_uniform_wait (n : ℕ) : ∃ k : ℕ, n < 54+2926*k := ⟨n,by omega⟩

theorem at_failure (m : ℕ) (h : 30 ≤ m) (w : List Bool) (flips : swaps false w = 2*m-6) :
    fare m w 13 = 6*m-15 ∧ fare m w (m+10) = 8*m-21 ∧ fare m w (3*m) = 8*m-20 ∧
    resolves (fare m w) id (pair m) (8*m-21) 13 ∧
    ¬resolves (fare m w) id (locations m false) (8*m-21) 13 := by
  obtain ⟨l,r,s,_⟩ := marked m h w
  have a : fare m w 13 = 6*m-15 := by omega
  have b : fare m w (m+10) = 8*m-21 := by split at s <;> omega
  have c : fare m w (3*m) = 8*m-20 := by omega
  refine ⟨a,b,c,(resolves_iff ..).mpr ⟨⟨13,by simp [pair],by omega⟩,?_⟩,?_⟩
  · intro i hi le
    simp [pair] at hi
    rcases hi with rfl|rfl
    · rfl
    · omega
  · intro fail
    have bad := (resolves_iff ..).mp fail |>.2 (m+10) (by simp [locations]) b.le
    simp at bad
    omega

/-- No number of test visits depending only on this seven-row
observation table can certify the two-row shortcut across its lifts. -/
theorem arbitrary_delay (n : ℕ) :
    ∃ (k : ℕ) (w : List Bool),
      (∀ g, (locations (size k) g).map signal = (locations 30 g).map signal) ∧
      (∀ v : List Bool, v.length ≤ n →
        Equivalent (fare (size k) v) id (locations (size k) false) (pair (size k))) ∧
      n < w.length ∧
      resolves (fare (size k) w) id (pair (size k)) (219 + 11704*k) 13 ∧
      ¬ resolves (fare (size k) w) id (locations (size k) false) (219 + 11704*k) 13 := by
  obtain ⟨k,long⟩ := no_uniform_wait n
  let m := size k
  let w := alternating (2*m-6) false
  obtain ⟨le,sw⟩ := all_switch (2*m-6) false
  have base : 30 ≤ m := by unfold m size; omega
  obtain ⟨_,_,_,cheap,full⟩ := at_failure m base w sw
  have width : n < w.length := by rw [show w.length = 2*m-6 from le];unfold m size;omega
  refine ⟨k,w,observations k,(first_failure ..).mpr long,width,?_⟩
  rw [show 219 + 11704*k = 8*m-21 by unfold m size;omega]
  exact ⟨cheap,full⟩

open Lean in
run_cmd do
  let results := [``recurrence,``table,``marked,``save,``exact_switch,``changes_le,``all_switch,
    ``horizon,``lift_signal,``observations,``base,``complete_roster,``first_failure,
    ``no_uniform_wait,``at_failure,``arbitrary_delay]
  for c in results do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{results.length} named delay results checked."

end PrimeWorkshop.Waiting
