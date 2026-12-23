import Incidence
namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K

def data14 (x t : ℕ) := (along (15+x+t) 14).2 % 2

theorem data_exact (x t : ℕ) :
    data14 x t = Trace 14 1 (15+x) t := by
  rw [data14,along_exact]
  rfl

set_option maxHeartbeats 1600000 in
theorem two_marks : ∀ j : Fin 16, ∑ i : Fin 15, data14 i.val j.val ≤ 2 := by
  decide +kernel

theorem marks (t : ℕ) :
    ∑ i : Fin 15, Trace 14 1 (15+i.val) t ≤ 2 := by
  let r : Fin 16 := ⟨t%16,Nat.mod_lt _ (by decide)⟩
  have e (i : Fin 15) : Trace 14 1 (15+i.val) t = data14 i.val r.val := by
    rw [data_exact]
    have q : Trace 14 1 t = Trace 14 1 r.val :=
      (parity_phase (by decide : 0<14) _ _).mpr (Nat.mod_mod _ _).symm
    unfold Trace at q ⊢
    rw [Nat.add_comm _ t,Nat.add_comm _ r.val]
    exact congrFun q _
  simp_rw [e]
  exact two_marks _

theorem minimum14 {s : ℕ} (p : Fin s → ℕ) (ok : Distinguishes (taps 14 p) 14) :
    10≤s := by
  let f (i : Fin 15) := taps 14 p (15+i.val)
  have inj : Function.Injective f := by
    intro x y eq
    have a := ok (15+x.val) (by omega) (by omega) (15+y.val) (by omega) (by omega) eq
    exact Fin.ext (by omega)
  have bill := incidence (q:=2) f inj (fun j => marks (p j))
  omega

-- Take two readings, skip one. The skipped positions are 2, 5, 8 and 11.
def ten (i : Fin 10) := i.val + i.val/2

set_option maxHeartbeats 2400000 in
theorem tell_apart :
    ∀ x y : Fin 15, x≠y → ∃ i : Fin 10, data14 x.val (ten i)≠data14 y.val (ten i) := by
  decide +kernel

theorem ten_distinguish : Distinguishes (taps 14 ten) 14 := by
  intro x xl xh y yl yh eq
  by_contra ne
  obtain ⟨i,hi⟩ := tell_apart ⟨x-15,by omega⟩ ⟨y-15,by omega⟩ (by
    intro bad
    have h : x-15=y-15 := congrArg Fin.val bad
    omega)
  change data14 (x-15) (ten i) ≠ data14 (y-15) (ten i) at hi
  rw [data_exact,data_exact,Nat.add_sub_of_le xl,Nat.add_sub_of_le yl] at hi
  exact hi (congrFun eq i)

theorem ten_iff : Predict (taps 14 ten) 14 15 2 ↔ Only 14 :=
  (fixed_iff (by decide : 0<14) ten).trans (and_iff_left ten_distinguish)

theorem fewer {s : ℕ} (lt : s<10) (p : Fin s → ℕ) :
    ¬ Predict (taps 14 p) 14 15 2 := fun ok =>
  lt.not_ge (minimum14 p (((fixed_iff (by decide : 0<14) _).mp ok).2))

end Window.Live
