import Twin
namespace Window.Address
open Window.K Window.Warning Window.Samples

def cap16 (d L : ℕ) := if L<6 then 0 else if L<8 then 1 else max (L+3) (d+4)
def cap18 (d L : ℕ) := if L<5 then L else if L<8 then 7 else max L (d-2)
def cap20 (d L : ℕ) := if L<7 then 0 else max (L+1) (d-1)

variable {m a t d u L N B b : ℕ}

theorem at_zero : Decides m t d L 0 N := by
  intro n r _ _ _ _ _
  simp [Nat.mod_one]

theorem ladder {d L B N : ℕ} (yes : Decides m t d u b N)
    (no : ¬Decides m t d L (b+1) N) (le : u≤L) :
    Decides m t d L B N ↔ B≤b := by
  constructor
  · intro f
    exact le_of_not_gt fun h => no (fewer f le_rfl h)
  · exact fewer yes le

theorem at_start (law : Resolves m 0 t) : Decides m t d L L N := by
  intro n r _ _ _ _ e
  simpa only [zero_add] using (together law L n r).mpr ⟨by simp [Nat.mod_one],e⟩

theorem using_table {f : ℕ → Option ℕ} (read : ∀ n, 2^b ∣ ways n (2*m) →
    f (seen m t L n)=some (n%2^u)) (depth : b≤d) :
    Decides m t d L u N := by
  intro n r _ _ x y e
  have p := Nat.pow_dvd_pow 2 depth
  have ef := congrArg f e
  rw [read n (dvd_trans p x),read r (dvd_trans p y)] at ef
  exact Option.some.inj ef

theorem stairs16 (dl : 7≤d) (L B N : ℕ) :
    Decides 8 30 d L B N ↔ B≤cap16 d L := by
  unfold cap16
  split
  · next h =>
      have no : ¬Decides 8 30 d L 1 N := fun r => twin16 d N (fewer r (by omega) le_rfl)
      exact ladder (u:=L) at_zero no le_rfl
  · next h =>
    split
    · next l =>
      have no : ¬Decides 8 30 d L 2 N := fun r => twin16' d N (fewer r (by omega) le_rfl)
      have yes : Decides 8 30 d 6 1 N := using_table (f:=consult parityTable)
        (fun _ ok => one ok) dl
      exact ladder yes no (by omega)
    · next l =>
      rw [resolution16 dl (by omega),Nat.add_comm 3 L,Nat.add_comm 4 d]

theorem lower18 (dl : 11≤d) (N : ℕ) : Decides 9 11 d 8 (d-2) N := by
  have first : Decides 9 11 d 8 9 N := using_table (f:=consult rowTable)
    (fun _ h => nine h) dl
  intro n r ln lr x y e
  have f := extend (by decide : 18<2*2^4) (by decide : 6≤5+1)
    lift18 x y (first n r ln lr x y e)
  rwa [show 4+(d-6)=d-2 by omega] at f

theorem stairs18 (dl : 11≤d) (L B N : ℕ) :
    Decides 9 11 d L B N ↔ B≤cap18 d L := by
  unfold cap18
  split
  · next h =>
    have no : ¬ Decides 9 11 d L (L+1) N := by
      interval_cases L
      · exact twin18at0 d N
      · exact twin18at1 d N
      · exact twin18at2 d N
      · exact twin18at3 d N
      · exact twin18at4 d N
    exact ladder (at_start resolves18) no le_rfl
  · next h =>
    split
    · next l =>
      have no : ¬Decides 9 11 d L 8 N := fun r => twin18at7 d N (fewer r (by omega) le_rfl)
      have yes : Decides 9 11 d 5 7 N := using_table (f:=consult smallTable)
        (fun _ ok => seven ok) dl
      exact ladder yes no (by omega)
    · next l =>
      by_cases f : 9≤L
      · exact resolution18 f _ _ _
      rw [show L=8 by omega,max_eq_right (by omega : 8≤d-2)]
      have bad : ¬ Decides 9 11 d 8 (d-2+1) N := by
        intro ok
        have z := (resolution18 (by decide : 9≤9) d _ N).mp (fewer ok (by decide) le_rfl)
        omega
      exact ladder (lower18 dl N) bad le_rfl

theorem stairs20 (dl : 6≤d) (L B N : ℕ) :
    Decides 10 27 d L B N ↔ B≤cap20 d L := by
  unfold cap20
  split
  · next h =>
      have no : ¬Decides 10 27 d L 1 N := fun r => twin20 d N (fewer r (by omega) le_rfl)
      exact ladder (u:=L) at_zero no le_rfl
  · next h =>
    rw [resolution20 dl (by omega),Nat.add_comm 1 L]

end Window.Address
