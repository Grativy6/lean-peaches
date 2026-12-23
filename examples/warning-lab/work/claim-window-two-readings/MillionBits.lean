import FindAll
import Last0
import Last1
import Last2
import Last3

/- A large finite theorem with no supplied table of roots.
   The kernel computes all 16 branches from their low four bits. -/
namespace Window.Samples
open Window.K Window.Warning Window.Warning.Lift
set_option exponentiation.threshold 1200000
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem lift_floor (m n j start floor : ℕ) (hit : Extra n (2^m))
    (low : start ≤ n) (size : 2^(precision j) ≤ (along start (2^m)).2)
    (bound : ∀ i : Fin (2^m), floor ≤ climb m i.val j) :
    floor ≤ n := by
  have ok := grow m n start (precision j) hit low size
  have hi := bound (branch m n)
  change floor ≤ climb m (n%2^m) j at hi
  rw [←(climb_iff m j n).mp ok] at hi
  exact hi.trans (Nat.mod_le _ _)

theorem initial : above 16 (2^28) = [] := by decide +kernel
private theorem stage7 : ∀ i : Fin 16, 2^255 ≤ climb 4 i.val 7 := by decide +kernel
private theorem stage10 : ∀ i : Fin 16, 2^2046 ≤ climb 4 i.val 10 := by decide +kernel
private theorem stage13 : ∀ i : Fin 16, 2^16378 ≤ climb 4 i.val 13 := by decide +kernel
private theorem stage16 : ∀ i : Fin 16, 2^131070 ≤ climb 4 i.val 16 := by decide +kernel

theorem stage19 : ∀ i : Fin 16, 2^1048572 ≤ climb 4 i.val 19 := by
  rintro ⟨i,lt⟩
  change 2^1048572 ≤ climb 4 i 19
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact final0
  · exact final1
  · exact final2
  · exact final3
  · exact final4
  · exact final5
  · exact final6
  · exact final7
  · exact final8
  · exact final9
  · exact final10
  · exact final11
  · exact final12
  · exact final13
  · exact final14
  · exact final15

theorem best_stage19 :
    (∀ n, 2^1048574 ∣ ways n 16 → 2^1048572 ≤ n) ∧
    ∃ n, 2^1048574 ∣ ways n 16 ∧ n < 2^1048573 := by
  constructor
  · intro n d
    have hi := stage19 (branch 4 n)
    change 2^1048572 ≤ climb 4 (n%2^4) 19 at hi
    rw [←(climb_iff 4 19 n).mp d] at hi
    exact hi.trans (Nat.mod_le _ _)
  · exact ⟨climb 4 4 19,(climb_ok 4 4 19 (by decide)).2.2,by decide +kernel⟩

theorem next16 (n : ℕ) (hit : Extra n 16) (later : n ≠ 33) :
    2^1048572 ≤ n ∧ n%2^1048578 = climb 4 (n%16) 19 := by
  have h0 : 2^28 ≤ n := by
    by_contra! lt
    have e := (from_half n 16 _ lt).mp hit
    rw [initial] at e
    exact later (e.resolve_right List.not_mem_nil)
  have h1 := lift_floor 4 n 7 _ _ hit h0 (by decide +kernel) stage7
  have h2 := lift_floor 4 n 10 _ _ hit h1 (by decide +kernel) stage10
  have h3 := lift_floor 4 n 13 _ _ hit h2 (by decide +kernel) stage13
  have h4 := lift_floor 4 n 16 _ _ hit h3 (by decide +kernel) stage16
  have h5 := lift_floor 4 n 19 _ _ hit h4 (by decide +kernel) stage19
  exact ⟨h5,(climb_iff 4 19 n).mp (grow 4 n _ _ hit h4 (by decide +kernel))⟩

theorem million_bits (n : ℕ) (hi : n < 2^1048572) :
    Extra n 16 ↔ n = 33 := by
  constructor
  · intro h
    by_contra neq
    exact (Nat.not_le.mpr hi) (next16 n h neq).1
  · rintro rfl
    exact halfway 16

end Window.Samples
