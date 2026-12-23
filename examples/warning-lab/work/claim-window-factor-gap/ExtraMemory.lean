import DistantView
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {b m : ℕ}

/-- The observer gets every present and future low count at width b.
Only the time series of prime-clock disagreements is requested back. -/
def CanRead (b m : ℕ) :=
  ∃ keep : ℕ → Fin m, ∃ read : (ℕ → ℕ) → Fin m → ℕ → ℕ,
    ∀ n, read (Lift.Trace 16 b n) (keep n)=marks n

theorem need_323 (b m : ℕ) : CanRead (b+1) m ↔ 323≤m := by
  constructor
  · rintro ⟨keep,read,H⟩
    let p := 2^(4+(b+1))
    have merge (i : ℕ) : read (Lift.Trace 16 (b+1) 0) (keep (p*i))=marks (p*i) := by
      have e := all_one_view 0 b i
      rw [zero_add] at e
      rw [←e];exact H _
    apply WispCapacity.capacity (fun i : Fin 323 => keep (p*i.val))
    intro i j eq
    have both := (merge i.val).symm.trans ((congrArg (read (Lift.Trace 16 (b+1) 0)) eq).trans
      (merge j.val))
    have c : Nat.Coprime 323 p := (by decide : Nat.Coprime 323 2).pow_right _
    have same := Nat.ModEq.cancel_left_of_coprime c ((marks_iff ..).mp both)
    exact Fin.ext (same.eq_of_lt_of_lt i.isLt j.isLt)
  intro enough
  refine ⟨fun n => ⟨n%323,(Nat.mod_lt _ (by decide)).trans_le enough⟩,
    fun _ i => marks i.val,fun n => (marks_iff _ _).mpr (Nat.mod_modEq _ _)⟩

theorem nine_private (b w : ℕ) : CanRead (b+1) (2^w) ↔ 9≤w := by
  rw [need_323]
  constructor
  · intro h
    by_contra! l
    have := Nat.pow_le_pow_right (by decide : 0<2) (show w≤8 by omega)
    omega
  intro ge
  exact le_trans (show 323≤2^9 by decide) (Nat.pow_le_pow_right (by decide) ge)

theorem corner (b start : ℕ) :
    ∃ n, start≤n ∧ Lift.Trace 16 (b+1) n=Lift.Trace 16 (b+1) 33 ∧
      reject n=1 ∧ ¬Extra n 16 := by
  let p := 2^(4+(b+1))
  have pos : 0<p := Nat.two_pow_pos _
  have find : ∃ i ∈ range 323, reject (33+p*start+p*i) = 1 := by
    by_contra! none
    have zero : (∑ i∈range 323, reject (33+p*start+p*i))=0 := by
      apply sum_eq_zero
      intro i hi
      have h := none _ hi
      unfold reject at *
      split <;> simp_all
    have tally := low_bits (33+p*start) (4+(b+1))
    change (∑ i∈range 323, reject (33+p*start+p*i))=160 at tally
    omega
  obtain ⟨i,_,no⟩ := find
  refine ⟨33+p*start+p*i,?_,?_,no,fun h => (by have := passes_both h;omega)⟩
  · have := Nat.le_mul_of_pos_left start pos
    omega
  rw [add_assoc,←mul_add]
  exact all_one_view _ _ _

theorem no_binary_decoder (b : ℕ) :
    ¬ ∃ answer : (ℕ → ℕ) → Prop, ∀ n, (answer (Lift.Trace 16 (b+1) n) ↔ Extra n 16) := by
  rintro ⟨f,h⟩
  obtain ⟨n,_,eq,_,bad⟩ := corner b 34
  exact bad ((h n).mp (eq.symm ▸ (h 33).mpr (halfway 16)))

theorem at_seventeen : Lift.Trace 16 17 2097185=Lift.Trace 16 17 33 ∧
    Extra 33 16 ∧ ¬Extra 2097185 16 :=
  ⟨all_one_view 33 16 1,halfway _,fun h =>
    (by decide : reject 2097185≠0) (passes_both h)⟩

theorem at_forty_two : Lift.Trace 16 42 351843720888353=Lift.Trace 16 42 33 ∧
    Extra 33 16 ∧ ¬Extra 351843720888353 16 :=
  ⟨all_one_view 33 41 5,halfway _,fun h =>
    (by decide : reject 351843720888353≠0) (passes_both h)⟩

end Window.FactorGap
