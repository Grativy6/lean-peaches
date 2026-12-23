import Boxes12

noncomputable section
namespace Twelve
open Polynomial Finset

abbrev Tag := ZMod (2^68)

def rz (i : ℕ) := PadicInt.toZModPow (p:=2) i

theorem rz_dvd {x : D} {k : ℕ} : rz k x = 0 ↔ (2:D)^k ∣ x := by
  rw [← RingHom.mem_ker]
  unfold rz
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  norm_num

theorem equal_mod {x y : D} {k : ℕ} :
    rz k x = rz k y ↔ (2:D)^k ∣ (x-y) := by
  rw [← rz_dvd,map_sub,sub_eq_zero]

def valSum (w : I → J → ℕ) (x : V) (i : I) := ∑ j, x j * w i j
def oddProd (u : I → J → Dˣ) (x : V) (i : I) : Dˣ := ∏ j, u i j ^ x j

theorem ev_word (g : J → Poly) (r : I → D) (hr : Split r) (w : I → J → ℕ) (u : I → J → Dˣ)
    (cert : ∀ i j, see (r i) (g j) = (u i j:D)*2^(w i j)) (x : V) (i : I) :
    see (r i) (word g x) = (oddProd u x i:D) * 2^(valSum w x i) := by
  rw [word_at _ (root_at _ hr i)]
  simp only [cert, mul_pow, prod_mul_distrib,oddProd,valSum]
  congr 1
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  rw [← pow_mul, Nat.mul_comm]

theorem congr_norm (r : I → D) (hr : Split r) (U V : Poly)
    (x y : I → Dˣ) (s : I → ℕ) (hx : ∀ i, see (r i) U = (x i:D)*2^(s i))
    (hy : ∀ i, see (r i) V = (y i:D)*2^(s i))
    (tags : ∀ i, rz 68 (x i:D) = rz 68 (y i:D)) (m : ℕ) :
    (2:ℤ)^((∑ i, s i)+68) ∣ N (U+scale (m:ℤ) V) - (1+(m:ℤ))^12*N V := by
  let xz : I → D := fun i => (x i:D)+(m:D)*(y i:D)
  let yz : I → D := fun i => (1+(m:D))*(y i:D)
  have eq : rz 68 (∏ i, xz i) = rz 68 (∏ i, yz i) := by
    rw [map_prod, map_prod]
    exact prod_congr rfl (fun i _ => by simp [xz,yz,tags,add_mul])
  have div := equal_mod.mp eq
  have e := (PadicInt.pow_p_dvd_int_iff (p:=2) ((∑ i, s i)+68)
      (N (U+scale (m:ℤ) V) - (1+(m:ℤ))^12*N V)).mp
  norm_num only [Nat.cast_ofNat] at e
  apply e
  push_cast
  rw [prod_at _ hr,prod_at _ hr]
  have f1 (i : I) :
      see (r i) (U+scale (m:ℤ) V) = xz i * 2^(s i) := by
    rw [see_add,see_scale,hx,hy]
    simp [xz]
    ring
  have f2 : (1+(m:D))^12 * (∏ i, see (r i) V) = ∏ i, (yz i*2^(s i)) := by
    simp only [yz,hy,mul_assoc]
    conv_rhs => rw [prod_mul_distrib]
    simp [I]
  rw [f2]
  simp only [f1,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [← sub_mul,pow_add,mul_comm ((2:D)^(∑ i,s i))]
  exact mul_dvd_mul_right div _

end Twelve
