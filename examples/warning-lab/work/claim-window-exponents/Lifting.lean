import Repeats
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

variable {s : List Meter}

def initial : List ℕ := 32 :: List.range 17

theorem starts : b∈initial ↔ original b := by
  rw [initial,List.mem_cons,List.mem_range,original]
  omega

/-- A lift needs only those offsets whose lower reading was possible. -/
def adds (base factor : ℕ) (table : List Meter) :=
  initial.all fun z => (List.range (factor-1)).all fun i =>
    !(reads table (z+base*(i+1)))

theorem lift (first : Tight m) (positive : 0<m) (factor : 0<k)
    (ok : Safe 16 s) (div : aligned (m*k) s=true)
    (new : adds m k s=true) : Tight (m*k) := by
  intro b obs
  have r := first b (project (dvd_mul_right _ _) obs)
  have rem : b%(m*k)%m=b%m := Nat.mod_mul_right_mod ..
  rw [←rem] at r
  let a := b%(m*k)
  change original a
  change original (a%m) at r
  have below : a<m*k := Nat.mod_lt _ (Nat.mul_pos positive factor)
  have strict : a/m<k := (Nat.div_lt_iff_lt_mul positive).mpr (by rwa [mul_comm])
  by_cases zero : a/m=0
  · rwa [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul positive).mp
      (show a/m<1 by omega) |>.trans_le (by simp))] at r
  have nz : 1≤a/m := Nat.pos_of_ne_zero zero
  have lt : a/m-1<k-1 := by
    generalize a/m=j at nz strict ⊢
    omega
  have left := List.all_eq_true.mp new (a%m) (starts.mpr r)
  have bad := List.all_eq_true.mp left (a/m-1) (List.mem_range.mpr lt)
  have good : reads s a=true := keep obs ok div
  rw [Nat.sub_add_cancel nz,Nat.mod_add_div,good] at bad
  contradiction

theorem actual (h : Tight m) (eq : ways n 16=2^b) : original (b%m) :=
  h b (observed eq m)

theorem shrink (h : Tight m) (dv : d∣m) (pd : 32<d) (eq : ways n 16=2^b) :
    original (b%d) := by
  have t := actual h eq
  rw [←Nat.mod_mod_of_dvd b dv,Nat.mod_eq_of_lt (by unfold original at t;omega : b%m<d)]
  exact t

end Window.Exponents
