import SixBits
namespace Six
open Window.K Window.Warning

theorem bounds (a : ℕ) (A : a<64) :
    2^level a ∣ ways (witness a) 18 ∧
    (level a=6 ∨ (¬ 2^(level a+1) ∣ ways a 18) ∧ 2^(level a+1) ∣ delta a) := by
  have g := List.all_eq_true.mp table a (List.mem_range.mpr A)
  simp only [guard,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    counted,←Nat.dvd_iff_mod_eq_zero] at g
  refine ⟨g.1,g.2.imp_right (fun ⟨e,h⟩ => ⟨fun bad => e (Nat.mod_eq_zero_of_dvd bad),?_⟩)⟩
  exact (Nat.modEq_iff_dvd' (ways_mono_runs 18 a (a+64) (by omega))).mp h

theorem high (a d n : ℕ) (D : d ≤ 6) (eq : n%64=a) (zero : 2^d ∣ ways n 18) :
    d ≤ level a := by
  have A : a<64 := eq ▸ Nat.mod_lt _ (by decide : 0<64)
  by_contra! h
  obtain ⟨no,e⟩ := (bounds a A).2.resolve_left (by omega)
  have H := affine a (n/64)
  rw [←eq,Nat.mod_add_div,eq] at H
  have m : 2^(level a+1) ∣ 64 := Nat.pow_dvd_pow 2 (n:=6) (by omega)
  exact no ((Nat.dvd_add_left (dvd_mul_of_dvd_right e _)).mp
    ((H.dvd_iff m).mp (dvd_trans (Nat.pow_dvd_pow 2 h) zero)))

theorem late (a d b : ℕ) (A : a<64) (h : d ≤ level a) (D : d ≤ 6) :
    ∃ n, b < n ∧ n%64=a ∧ 2^d ∣ ways n 18 := by
  let t := 64*(b+1)
  refine ⟨witness a+64*t,by unfold t;omega,?_,?_⟩
  · rw [Nat.add_mul_mod_self_left,witness,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt A]
  · have m : 2^d ∣ 64 := Nat.pow_dvd_pow 2 (n:=6) D
    apply ((affine (witness a) t).dvd_iff m).mpr
    exact dvd_add (dvd_trans (Nat.pow_dvd_pow 2 h) (bounds a A).1)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left m _) _)

def possible (d a : ℕ) := ∃ n, n%64=a ∧ 2^d ∣ ways n 18

theorem possible_iff (d a : ℕ) (D : d≤6) :
    possible d a ↔ a<64 ∧ d≤level a := by
  constructor
  · rintro ⟨n,eq,h⟩
    exact ⟨eq ▸ Nat.mod_lt _ (by decide : 0<64),high _ _ _ D eq h⟩
  · rintro ⟨A,h⟩
    obtain ⟨n,_,hn⟩ := late a d 0 A h D
    exact ⟨n,hn⟩

def population (d : ℕ) := ((List.range 64).filter (fun a => decide (d≤level a))).length

theorem cut (d : ℕ) (D : d≤6) : population d ≤ 18 ↔ 5≤d := by
  interval_cases d <;> decide +kernel

theorem counts : (List.range 7).map population = [64,48,32,24,20,18,17] := by decide +kernel

end Six


namespace Six
open Finset Window.K

def scarce (b d c : ℕ) := ∀ s : Finset ℕ,
    (∀ a ∈ s, ∃ n, b<n ∧ n%64=a ∧ 2^d ∣ ways n 18) → s.card ≤ c

/-- A bound on the number of different low words, with arbitrary delay. -/
theorem exact_count (b d c : ℕ) (D : d≤6) : scarce b d c ↔ population d≤c := by
  let l := (List.range 64).filter fun a => decide (d≤level a)
  have E : l.toFinset.card = population d :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  have P (a : ℕ) : a ∈ l.toFinset ↔ a<64 ∧ d≤level a := by
    simp [l]
  rw [←E]
  constructor
  · intro h
    apply h
    intro a M
    exact late a d b ((P a).mp M).1 ((P a).mp M).2 D
  · intro u s H
    apply le_trans _ u
    apply card_le_card
    intro a A
    obtain ⟨n,_,ne,k⟩ := H a A
    exact (P a).mpr ((possible_iff d a D).mp ⟨n,ne,k⟩)

theorem threshold (b d : ℕ) : scarce b d 18 ↔ 5≤d := by
  by_cases h : d≤6
  · exact (exact_count b d 18 h).trans (cut d h)
  suffices t : scarce b d 18 from iff_of_true t (by omega)
  intro s H
  apply (exact_count b 5 18 (by decide)).mpr ((cut 5 (by decide)).mpr le_rfl) s
  intro a A
  obtain ⟨n,L,R,H'⟩ := H a A
  exact ⟨n,L,R,dvd_trans (Nat.pow_dvd_pow 2 (by omega : 5≤d)) H'⟩

end Six
