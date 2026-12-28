import DeepSeeds

namespace Six
open Short Window.K Finset

def seeds : List (ℕ × ℕ) :=
  [(432003,32),(408324,32),(591366,33),(329735,32),(233480,32),(897033,33),(604170,35),(819211,32),(327692,32),(819213,34),(917518,33),(524303,32),(16,32),(17,33),(18,34),(589722,35),(37,38),(894885,38)]

def quick (x : ℕ) : ℤ := (sums x 18).2
theorem quick_row (x : ℕ) : quick x=row 18 x := by
  simp only [quick,sums_spec,Short.row,Nat.cast_mul]

def ready (p : ℕ × ℕ) :=
  let (x,q) := p
  decide (q+2≤20+20) && quick x % 2^q == 0 &&
    (quick (x+2^20)-quick x-2^q) % 2^(q+1) == 0

set_option maxHeartbeats 1200000 in
theorem tested : seeds.all ready=true := by decide +kernel

theorem planted (x q : ℕ) (H : (x,q) ∈ seeds) : Seed (row 18) x 20 q := by
  have T := List.all_eq_true.mp tested (x,q) H
  simpa only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,quick_row,
    ← Int.dvd_iff_emod_eq_zero,Seed,and_assoc] using T

theorem keep {x q : ℕ} (H : (x,q) ∈ seeds) (d b : ℕ) :
    ∃ n, b<n ∧ x ≡ n [MOD 2^20] ∧ 2^d ∣ ways n 18 := by
  have P : shape (16+2) 1 (before 18+18) (row 18) := by simpa using monic 18
  obtain ⟨n,L,E,_,D,_⟩ := climb P (planted _ _ H) (b+d+16)
  refine ⟨n,by omega,E,?_⟩
  have z : ¬ (2:ℤ)^(16+1) ∣ ((18:ℕ).factorial:ℤ) := by decide +kernel
  have j : (2:ℤ)^(d+16) ∣ row 18 n := dvd_trans (pow_dvd_pow _ (by omega)) D
  have r := strip (w:=16) (r:=d) (y:=ways n 18) z j
  exact_mod_cast r

def bytes := seeds.map fun p => p.1%256
theorem pair : 37 ∈ bytes ∧ 165 ∈ bytes := by decide +kernel
theorem attainable (a d b : ℕ) (A : a ∈ bytes) :
    ∃ n, b<n ∧ n%256=a ∧ 2^d ∣ ways n 18 := by
  obtain ⟨⟨x,q⟩,M,rfl⟩ := List.mem_map.mp A
  obtain ⟨n,L,E,D⟩ := keep M d b
  exact ⟨n,L,E.symm.of_dvd (by decide : 256∣2^20),D⟩

theorem cover : (List.range 64).all (fun a => !decide (6 ≤ level a) ||
    bytes.any (fun v => v%64==a)) = true := by decide +kernel

theorem forever (a d b : ℕ) (A : a<64) (M : 6≤level a) :
    ∃ n, b<n ∧ n%64=a ∧ 2^d ∣ ways n 18 := by
  have e := List.all_eq_true.mp cover a (List.mem_range.mpr A)
  simp [M,List.any_eq_true] at e
  obtain ⟨v,V,vA⟩ := e
  obtain ⟨n,L,N,D⟩ := attainable v d b V
  exact ⟨n,L,by rw [←Nat.mod_mod_of_dvd n (by decide : 64 ∣ 256),N,vA],D⟩

end Six


namespace Six
open Window.K Finset

theorem exact_any (b d c : ℕ) :
    scarce b d c ↔ population (min d 6)≤c := by
  by_cases h : d ≤ 6
  · rw [min_eq_left h]
    exact exact_count _ _ _ h
  rw [min_eq_right (by omega : 6≤d),← exact_count b 6 c (by decide)]
  constructor
  · intro H s A
    apply H
    intro a M
    obtain ⟨n,_,E,Z⟩ := A a M
    exact forever _ _ _ (E ▸ Nat.mod_lt _ (by decide : 0<64))
      (high a 6 n (by decide) E Z)
  · intro H s A
    apply H
    intro a M
    obtain ⟨n,L,E,Z⟩ := A a M
    exact ⟨n,L,E,dvd_trans (Nat.pow_dvd_pow 2 (by omega : 6≤d)) Z⟩

theorem loss (b d : ℕ) (D : 6≤d) : scarce b d 17 ∧ ¬scarce b d 16 := by
  rw [exact_any,exact_any,min_eq_right D]
  decide +kernel

end Six
