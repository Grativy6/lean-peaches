import Intervals
namespace Window.Amp
open Window.K

-- The lcm of s+1 consecutive values ending at u.
def across (u : ℕ) : ℕ → ℕ
  | 0 => u
  | i+1 => Nat.lcm (across u i) (u-(i+1))

def common (k n a : ℕ) := across (n+a) (k+a)
def spacing (k n a : ℕ) := common k n a / (common k n a).gcd (L k)

theorem across_rule (u s y : ℕ) :
    across u s ∣ y ↔ ∀ i≤s, u-i ∣ y := by
  induction s with
  | zero => simp [across]
  | succ s ih =>
    rw [across,Nat.lcm_dvd_iff,ih]
    exact ⟨fun ⟨h,e⟩ i l => if w : i=s+1 then w.symm ▸ e else h i (by omega),
      fun h => ⟨fun i le => h i (by omega),h _ le_rfl⟩⟩

theorem across_pos (u s : ℕ) (lt : s<u) : 0<across u s := by
  induction s with
  | zero => exact lt
  | succ s ih =>
    rw [across]
    exact Nat.lcm_pos (ih (by omega)) (by omega)

theorem spacing_spec {A B : ℕ} (p : 0<B) (z : ℕ) :
    A/A.gcd B ∣ z ↔ A ∣ B*z := by
  let g := A.gcd B
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ p
  have cmd := Nat.coprime_div_gcd_div_gcd gp
  have da : g*(A/g)=A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have db : g*(B/g)=B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have e : A∣B*z ↔ A/g ∣ B/g*z := by
    rw [←Nat.mul_dvd_mul_iff_left (b:=A/g) gp,da,←Nat.mul_assoc,db]
  rw [e]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,cmd.dvd_of_dvd_mul_left⟩

theorem spacing_pos {k n : ℕ} (lt : k<n) (a : ℕ) : 0<spacing k n a := by
  have p : 0<common k n a := across_pos _ _ (by omega)
  exact Nat.div_pos (Nat.le_of_dvd p (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ p)

theorem same_spacing (k n a x y : ℕ) :
    x ≡ y [MOD spacing k n a] ↔
      ∀ i≤k+a, n+a-i ∣ L k*distance x y := by
  rw [←across_rule,←Nat.ModEq.comm,Nat.modEq_iff_dvd,←Int.natAbs_dvd_natAbs]
  change spacing k n a ∣ distance x y ↔ common k n a ∣ L k*distance x y
  exact spacing_spec (Nat.lcmUpto_pos _) _

theorem match_transfer {q k x y : ℕ} {z : ℤ} (h : (q:ℤ) ∣ (L k:ℤ)*((y:ℤ)-z))
    (eq : q ∣ L k*distance x y) : (q:ℤ) ∣ (L k:ℤ)*((x:ℤ)-z) := by
  have d : (q:ℤ) ∣ (L k:ℤ)*((x:ℤ)-y) :=
    Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_mul];exact eq)
  rw [←sub_add_sub_cancel (x:ℤ) y z,mul_add]
  exact dvd_add d h

theorem same_iff {k n a x y : ℕ} (ok : Agrees k n y a) :
    Agrees k n x a ↔ x ≡ y [MOD spacing k n a] := by
  rw [same_spacing]
  refine ⟨fun h => every_factor h ok,fun e => ⟨?_,?_⟩⟩
  · intro r
    have h := e (a+r.val) (by omega)
    rw [show n+a-(a+r.val)=n-r.val by omega] at h
    exact match_transfer (ok.1 r) h
  · intro t
    have h := e (a-t.val) (by omega)
    rw [show n+a-(a-t.val)=n+t.val by omega] at h
    exact match_transfer (ok.2 t) h

theorem exact_record {k n : ℕ} (lo : k≤n) (a x : ℕ) :
    Agrees k n x a ↔ x ≡ ways n k [MOD spacing k n a] :=
  same_iff (honest _ _ _ lo)

end Window.Amp
