import Inverse

/- A public reading is the current count modulo 2^b. Private state
   accompanies it. The receiver must give every subsequent reading,
   including today's. The receiver may use any functions whatsoever. -/
namespace Window.Warning.Lift
open Window.K

def snapshot (k b n : Nat) := ways n k % 2^b

def Alone (k b bits : Nat) : Prop :=
  ∃ save : Nat → Fin (2^bits), ∃ read : Fin (2^bits) → Nat → Nat,
    ∀ n, read (save n) = Trace k b n

def WithPublic (k b bits : Nat) : Prop :=
  ∃ save : Nat → Fin (2^bits), ∃ read : Nat → Fin (2^bits) → Nat → Nat,
    ∀ n, read (snapshot k b n) (save n) = Trace k b n

theorem alone_iff (m k b bits : Nat) (lo : 2^m ≤ k) (hi : k < 2*2^m) :
    Alone k (b+1) bits ↔ m+(b+1) ≤ bits := by
  constructor
  · rintro ⟨save,read,h⟩
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply WispCapacity.capacity (fun i : Fin (2^(m+(b+1))) => save i.val)
    intro i j eq
    have t := (h i.val).symm.trans ((congrArg read eq).trans (h j.val))
    have e := (trace_iff m k b _ _ lo hi).mp t
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at e
    exact Fin.ext e
  · intro enough
    let save := fun n : Nat =>
      (⟨n%2^(m+(b+1)),Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) enough)⟩ : Fin (2^bits))
    refine ⟨save,fun x => Trace k (b+1) x.val,?_⟩
    intro n
    apply (trace_iff m k b _ _ lo hi).mpr
    exact Nat.mod_mod _ _

-- Combine two bounded observations without assuming a particular code.
def pack {a b : Nat} (x : Fin a) (y : Fin b) : Fin (a*b) :=
  ⟨x.val + a*y.val, by
    have u := Nat.mul_le_mul_left a (show y.val+1 ≤ b from y.isLt)
    rw [Nat.mul_succ] at u
    have := x.isLt
    omega⟩

theorem unpack {a b : Nat} {x x' : Fin a} {y y' : Fin b}
    (eq : pack x y = pack x' y') : x=x' ∧ y=y' := by
  have e := congrArg Fin.val eq
  change x.val + a*y.val = x'.val + a*y'.val at e
  have f := congrArg (· % a) e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at f
  rw [f] at e
  exact ⟨Fin.ext f, Fin.ext (Nat.mul_left_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)
    (Nat.add_left_cancel e))⟩

-- There are at least k classes with an even snapshot in the first 2p residues.
-- Selecting their repeats gives k*2^b inputs distinguishable by their
-- future, while their public observations use at most 2^b values.
private def special (p k i : Nat) := (i%k + 1) + (2*p)*(i/k)

private theorem special_lt (p k i b : Nat) (lo : 0 < k) (hi : k < 2*p) (id : i < k*2^b) :
    special p k i < (2*p)*2^b := by
  have div := Nat.div_lt_of_lt_mul id
  have top := Nat.mul_le_mul_left (2*p) (show i/k+1 ≤ 2^b from div)
  rw [Nat.mul_succ] at top
  have := Nat.mod_lt i lo
  unfold special
  omega

private theorem special_inj (p k i j : Nat) (lo : 0 < k) (hi : k < 2*p)
    (eq : special p k i = special p k j) : i=j := by
  have ri := Nat.mod_lt i lo
  have rj := Nat.mod_lt j lo
  unfold special at eq
  have e := congrArg (· % (2*p)) eq
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : i%k+1 < 2*p),Nat.mod_eq_of_lt (by omega : j%k+1 < 2*p)] at e
  have es := Nat.succ.inj e
  rw [es] at eq
  have dd := Nat.mul_left_cancel (by omega : 0<2*p) (Nat.add_left_cancel eq)
  exact (Nat.mod_add_div i k).symm.trans (by rw [es,dd,Nat.mod_add_div])

private theorem public_even (m k b i : Nat) (lower : 2^m ≤ k) (lo : 0 < k) (hi : k < 2*2^m) :
    2 ∣ snapshot k (b+1) (special (2^m) k i) := by
  have p := (period_iff m k 0 0 (2*2^m*(i/k)) lower hi).mpr
    (by rw [Nat.add_zero,Nat.pow_succ'];exact Nat.dvd_mul_right _ _)
  have eq := p (i%k+1) (Nat.zero_le _)
  rw [saturated (i%k+1) k (by exact Nat.mod_lt i lo)] at eq
  have u : 2 ∣ 2^(i%k+1) := by rw [Nat.pow_succ'];exact Nat.dvd_mul_right _ _
  have d : 2 ∣ 2^(b+1) := by rw [Nat.pow_succ'];exact Nat.dvd_mul_right _ _
  apply Nat.dvd_of_mod_eq_zero
  unfold snapshot special
  rw [Nat.mod_mod_of_dvd _ d]
  exact eq.trans (Nat.mod_eq_zero_of_dvd u)

theorem private_floor (m k b bits : Nat) (lo : 2^m ≤ k) (hi : k < 2*2^m)
    (h : WithPublic k (b+1) bits) : k ≤ 2^bits := by
  obtain ⟨save,read,ok⟩ := h
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos m) lo
  let n := special (2^m) k
  let x : Nat → Fin (2^b) := fun i =>
    ⟨snapshot k (b+1) (n i)/2,by
      have t : snapshot k (b+1) (n i) < 2^(b+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [Nat.pow_succ] at t
      omega⟩
  have pin (i : Nat) : (x i).val * 2 = snapshot k (b+1) (n i) :=
    Nat.div_mul_cancel (public_even _ _ _ _ lo pos hi)
  have cap : k*2^b ≤ 2^b*2^bits := by
    apply WispCapacity.capacity (fun i : Fin (k*2^b) => pack (x i.val) (save (n i.val)))
    intro i j merge
    obtain ⟨ex,ey⟩ := unpack merge
    have pub := (pin i.val).symm.trans ((congrArg (fun v : Fin (2^b) => v.val * 2) ex).trans (pin j.val))
    have e := ok (n i.val)
    rw [pub,ey,ok] at e
    have same := (trace_iff m k b _ _ lo hi).mp e
    rw [Nat.pow_add,Nat.pow_succ,Nat.mul_comm (2^b),←Nat.mul_assoc,Nat.mul_comm (2^m) 2] at same
    rw [Nat.mod_eq_of_lt (special_lt _ _ _ _ pos hi j.isLt),
        Nat.mod_eq_of_lt (special_lt _ _ _ _ pos hi i.isLt)] at same
    exact Fin.ext (special_inj _ _ _ _ pos hi same.symm)
  rw [Nat.mul_comm (2^b)] at cap
  exact Nat.le_of_mul_le_mul_right cap (Nat.two_pow_pos b)

theorem dyadic_cost (m b bits : Nat) :
    WithPublic (2^m) (b+1) bits ↔ m ≤ bits := by
  have hi : 2^m < 2*2^m := by have := Nat.two_pow_pos m; omega
  constructor
  · intro h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (private_floor m _ b bits (Nat.le_refl _) hi h)
  · intro enough
    let save := fun n : Nat =>
      (⟨n%2^m,Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) enough)⟩ : Fin (2^bits))
    refine ⟨save,fun y x => Trace (2^m) (b+1) (rebuild m (b+1) x.val y),?_⟩
    intro n
    apply (trace_iff m _ b _ _ (Nat.le_refl _) hi).mpr
    have r := (rebuild_spec m (b+1) n (snapshot (2^m) (b+1) n)).mp (Nat.mod_mod _ _).symm
    change (rebuild m (b+1) (n%2^m) (snapshot (2^m) (b+1) n))%_ = _
    rw [←r,Nat.mod_mod]

end Window.Warning.Lift
