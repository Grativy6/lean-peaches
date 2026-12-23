import Signals

noncomputable section
namespace Window.FiniteHits
open Window.Warning Window.Warning.Lift Window.K

def Recover {α : Type} (see : ℕ → α) (k states : ℕ) :=
  ∃ save : ℕ → Fin states, ∃ read : α → Fin states → ℕ → Prop,
    ∀ n, read (see n) (save n) = Signal k n

theorem recover_iff {α : Type} (see : ℕ → α) (k states : ℕ) :
    Recover see k states ↔ ∃ save : ℕ → Fin states, ∀ x y, see x=see y →
      save x=save y → Signal k x=Signal k y := by
  constructor
  · rintro ⟨save,read,ok⟩
    exact ⟨save,fun x y a b => by rw [←ok,←ok y,a,b]⟩
  · rintro ⟨save,ok⟩
    refine ⟨save,fun p s t => ∃ i, see i=p ∧ save i=s ∧ Signal k i t,?_⟩
    intro n
    funext t
    apply propext
    constructor
    · rintro ⟨i,a,b,h⟩
      rw [ok i n a b] at h
      exact h
    · exact fun h => ⟨n,rfl,rfl,h⟩

-- The phase 0 occurs at 0,D,2D,...,(N/D)D and then again after N.
theorem state_floor {α : Type} {see : ℕ → α} {k N D states : ℕ} (h : Last k N)
    (p : 0<D) (meter : Meter see D) (ok : Recover see k states) :
    N/D+2 ≤ states := by
  obtain ⟨save,good⟩ := (recover_iff _ _ _).mp ok
  have sep (i j : Fin (N/D+2)) (lt : i<j) : save (i.val*D) ≠ save (j.val*D) := by
    have e : see (i.val*D) = see (j.val*D) := (meter _ _).mpr (by simp)
    have lo : i.val*D ≤ N := (Nat.le_div_iff_mul_le p).mp (by omega)
    exact fun eq => separate h lo (Nat.mul_lt_mul_of_pos_right lt p) (good _ _ e eq)
  apply WispCapacity.capacity (fun i : Fin (N/D+2) => save (i.val*D))
  intro i j eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact (sep i j lt eq).elim
  · exact same
  · exact (sep j i gt eq.symm).elim

-- Store the quotient while n is still live. Reserve one code for all later rows.
theorem state_ceiling {α : Type} {see : ℕ → α} {k N D states : ℕ} (h : Last k N)
    (meter : Meter see D) (enough : N/D+2 ≤ states) : Recover see k states := by
  let code := fun n : ℕ => if n≤N then n/D else N/D+1
  have safe (n : ℕ) : code n < states := by
    unfold code
    split
    · rename_i le
      have := Nat.div_le_div_right le (c:=D)
      omega
    · omega
  apply (recover_iff _ _ _).mpr
  refine ⟨fun i => ⟨code i,safe i⟩,?_⟩
  intro x y a b
  have e : code x=code y := congrArg Fin.val b
  have r := (meter x y).mp a
  rw [same_signal h]
  unfold code at e
  split at e <;> split at e
  · have l := Nat.mod_add_div x D
    rw [r,e,Nat.mod_add_div] at l
    exact Or.inl l.symm
  · have := Nat.div_le_div_right (by assumption : x≤N) (c:=D)
    omega
  · have := Nat.div_le_div_right (by assumption : y≤N) (c:=D)
    omega
  · omega

theorem exact_states {k N : ℕ} (h : Last k N) (b states : ℕ) :
    Recover (Trace k b) k states ↔ N/periodSize k b + 2 ≤ states := by
  have two := (last_exists _).mp ⟨N,h⟩
  have m := trace_meter (by omega : 0<k) b
  exact ⟨state_floor h (period_pos _ _) m,state_ceiling h m⟩

theorem private_price {k N : ℕ} (h : Last k N) (b bits : ℕ) :
    Recover (Trace k b) k (2^bits) ↔ width (N/periodSize k b + 2) ≤ bits := by
  rw [exact_states h,width_iff]

theorem one_more_bit {k N : ℕ} (h : Last k N) (b : ℕ) :
    Recover (Trace k b) k 2 ↔ N < periodSize k b := by
  rw [exact_states h]
  have a : N / periodSize k b < 1 ↔ N < 1 * periodSize k b := Nat.div_lt_iff_lt_mul (period_pos k b)
  rw [one_mul] at a
  omega

end Window.FiniteHits
