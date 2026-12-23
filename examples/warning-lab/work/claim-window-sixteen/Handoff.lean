import Resume

namespace Window.Warning.Lift
open Window.K

-- Zero public precision collapses the entire recorded trace.
theorem empty_view (k : Nat) : Alone k 0 0 ∧ WithPublic k 0 0 := by
  have h (n : Nat) : (fun _ : Nat => 0) = Trace k 0 n := by
    funext i
    simp [Trace,Nat.mod_one]
  exact ⟨⟨fun _ => ⟨0,by decide⟩,fun _ _ => 0,h⟩,⟨fun _ => ⟨0,by decide⟩,fun _ _ _ => 0,h⟩⟩

theorem private_sharp_iff (m k b : Nat) (lo : 2^m ≤ k) (hi : k < 2*2^m) :
    WithPublic k (b+1) m ↔ k = 2^m := by
  constructor
  · exact fun saved => Nat.le_antisymm (private_floor m k b m lo hi saved) lo
  · rintro rfl
    exact (dyadic_cost m b m).mpr (Nat.le_refl _)

-- At one public bit, the counting obstruction is exact for every
-- positive allowance. A non-power costs the entire standalone budget.
theorem one_bit_iff (m k bits : Nat) (lo : 2^m ≤ k) (hi : k < 2*2^m) :
    WithPublic k 1 bits ↔ k ≤ 2^bits := by
  constructor
  · exact private_floor m k 0 bits lo hi
  intro ok
  by_cases e : k = 2^m
  · subst k
    exact (dyadic_cost m 0 bits).mpr ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ok)
  have more : m < bits := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_lt_of_le (by omega : 2^m < k) ok)
  obtain ⟨save,read,h⟩ := (alone_iff m k 0 bits lo hi).mpr more
  exact ⟨save,fun _ => read,h⟩

-- Equality of a short window forces equality of all later samples.
-- Unlike the period proof, the window lemma needs no positivity assumption.
private theorem cancel_same {x y u v q : Nat} (eq : (x+u)%q=(y+v)%q) (lo : x%q=y%q) :
    u%q=v%q := by
  obtain ⟨a,b,h⟩ := Nat.mod_eq_mod_iff.mp eq
  obtain ⟨c,d,g⟩ := Nat.mod_eq_mod_iff.mp lo
  exact Nat.mod_eq_mod_iff.mpr ⟨a+d,b+c,by rw [Nat.add_mul,Nat.add_mul];omega⟩

theorem window_iff (k b x y : Nat) :
    (∀ j, j < k → Trace k b x j = Trace k b y j) ↔ Trace k b x = Trace k b y := by
  constructor
  · induction k with
    | zero =>
      intro _
      funext j
      simp [Trace,zero_limit]
    | succ k ih =>
      intro short
      have same : Trace k b x = Trace k b y := by
        apply ih
        intro j hj
        have later := short (j+1) (by omega)
        unfold Trace at *
        rw [←Nat.add_assoc,←Nat.add_assoc y,ways,ways] at later
        exact cancel_same later (short j (by omega))
      funext j
      induction j with
      | zero => exact short 0 (by omega)
      | succ j hj =>
        have a := congrFun same j
        unfold Trace at *
        rw [←Nat.add_assoc,←Nat.add_assoc y,ways,ways,Nat.add_mod,hj,a,←Nat.add_mod]
  · intro h j _; exact congrFun h j

-- With just one bit, the window cannot shrink by even a single observation.
theorem last_needed (k : Nat) (pos : 0 < k) :
    (∀ j, j+1 < k → Trace k 1 1 j = Trace k 1 2 j) ∧ Trace k 1 1 ≠ Trace k 1 2 := by
  constructor
  · intro j short
    unfold Trace
    rw [saturated _ _ (by omega),saturated _ _ (by omega),Nat.add_comm 1 j,Nat.add_comm 2 j,
        Nat.pow_add,Nat.pow_add]
    simp
    omega
  · intro e
    have step := congrFun e (k-1)
    unfold Trace at step
    rw [show 1+(k-1)=k by omega, show 2+(k-1)=k+1 by omega,saturated _ _ (Nat.le_refl _)] at step
    have eq := complementary k 0
    rw [Nat.add_zero,zero_limit,Nat.pow_succ] at eq
    have dv : 2 ∣ 2^k := by
      cases k with
      | zero => omega
      | succ z => rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _
    rw [Nat.pow_one] at step
    omega

theorem sixteen_costs (b bits : Nat) :
    (Alone 16 (b+1) bits ↔ 4+(b+1) ≤ bits) ∧
    (WithPublic 16 (b+1) bits ↔ 4 ≤ bits) :=
  ⟨alone_iff 4 16 b bits (by decide) (by decide),dyadic_cost 4 b bits⟩

end Window.Warning.Lift
