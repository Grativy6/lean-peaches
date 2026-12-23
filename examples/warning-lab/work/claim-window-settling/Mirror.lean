import Exceptional
import PrimeLevel

/- Reflection in the cubic S₃(x) = 1+(x³+5x)/6. A row is reflected
   modulo the *input* period, exactly twice the reading modulus. -/
namespace Window.Settling
open Window.K Window.Warning Window.Census Window.Cover Finset

def reflectRow (b n : ℕ) := (2^b - n%2^b)%2^b
def reflectValue (b y : ℕ) := (2+reflectRow b y)%2^b
def mirror (b : ℕ) := reflectValue b (signal b)

theorem cancel_row (b n : ℕ) :
    n+reflectRow b n ≡ 0 [MOD 2^b] := by
  unfold reflectRow
  rw [Nat.ModEq,Nat.add_mod_mod,←Nat.mod_add_mod,Nat.add_sub_of_le
    (Nat.le_of_lt (Nat.mod_lt n (Nat.two_pow_pos _))),Nat.mod_self,Nat.zero_mod]

theorem cancel_value (b y : ℕ) :
    y+reflectValue b y ≡ 2 [MOD 2^b] := by
  have h := (cancel_row b y).add_right 2
  rw [Nat.zero_add,add_assoc,add_comm (reflectRow b y) 2] at h
  rw [reflectValue,Nat.ModEq,Nat.add_mod_mod]
  exact h

theorem mirror_stream : Stream mirror := by
  intro a b le
  apply Nat.ModEq.add_left_cancel (coherent a b le)
  exact (cancel_value a _).trans ((cancel_value b _).of_dvd (Nat.pow_dvd_pow _ le)).symm

theorem reflected (b x z : ℕ) (h : x+z ≡ 0 [MOD 2^(b+1)]) :
    ways x 3+ways z 3 ≡ 2 [MOD 2^b] := by
  have d := Nat.modEq_zero_iff_dvd.mp h
  have e := dvd_trans d (Odd.nat_add_dvd_pow_add_pow x z (by decide : Odd 3))
  have u : 6*(ways x 3+ways z 3) = x^3+z^3+5*(x+z)+6*2 := by
    have xx : 6 * ways x 3 = x^3+5*x+6 := by exact_mod_cast cubic x
    have zz : 6 * ways z 3 = z^3+5*z+6 := by exact_mod_cast cubic z
    rw [mul_add,xx,zz]
    ring
  have eq : 6*(ways x 3+ways z 3) ≡ 6*2 [MOD 2^(b+1)] := by
    rw [u]
    have a := (Nat.modEq_zero_iff_dvd.mpr (dvd_add e (dvd_mul_of_dvd_right d 5))).add_right (6*2)
    rwa [zero_add] at a
  have both : 2*(3*(ways x 3+ways z 3)) ≡ 2*(3*2) [MOD 2*2^b] := by
    rw [←mul_assoc,←mul_assoc,←pow_succ']
    exact eq
  exact Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left b)) (Nat.ModEq.mul_left_cancel' (by decide) both)

theorem pair_card (b y z : ℕ) (eq : y+z ≡ 2 [MOD 2^b]) :
    (rows 3 b y).card = (rows 3 b z).card := by
  let p := b+1
  have small {x a : ℕ} (h : x ∈ rows 3 b a) : x < 2^p := by
    rw [mem_rows] at h
    rw [show p=(3:ℕ).log2+b by unfold p;rw [Nat.add_comm];rfl]
    exact h.1
  have go (a c x : ℕ) (pinned : a+c ≡ 2 [MOD 2^b]) (hx : x ∈ rows 3 b a) :
      reflectRow p x ∈ rows 3 b c := by
    rw [mem_rows] at hx ⊢
    have size : reflectRow p x < 2^p := Nat.mod_lt _ (Nat.two_pow_pos _)
    refine ⟨by rwa [show (3:ℕ).log2+b=p by unfold p;rw [Nat.add_comm];rfl],?_⟩
    exact Nat.ModEq.add_left_cancel hx.2
      (pinned.trans (reflected b x _ (cancel_row _ x)).symm)
  have back (x : ℕ) (lt : x < 2^p) : reflectRow p (reflectRow p x)=x := by
    have e := cancel_row p x
    rw [add_comm] at e
    exact (Nat.ModEq.add_left_cancel' _ ((cancel_row p _).trans e.symm)).eq_of_lt_of_lt
      (Nat.mod_lt _ (Nat.two_pow_pos p)) lt
  apply card_bij (fun i _ => reflectRow p i)
  · exact fun i hi => go _ _ i eq hi
  · intro i hi j hj same
    exact (back _ (small hi)).symm.trans ((congrArg (reflectRow p) same).trans (back _ (small hj)))
  · intro j hj
    exact ⟨_,go z y j (by rw [add_comm];exact eq) hj,back _ (small hj)⟩

theorem mirror_line (b : ℕ) (pos : 0 < b) :
    (rows 3 b (mirror b)).card = line 3 b :=
  (pair_card b (signal b) _ (cancel_value _ _)).symm.trans (reaches_line b pos)

theorem mirror_never : ¬Fixed 3 mirror :=
  (dichotomy (by decide) mirror_stream).mpr (fun b p => (mirror_line b p).ge)

theorem separation : signal 2 = 2 ∧ mirror 2 = 0 := by decide +kernel

end Window.Settling
