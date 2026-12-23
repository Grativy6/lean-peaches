import LastTie
namespace Window.FixedPair
open Window.PrimeBand Window.Turn

-- Clear the denominator once per degree. All operations are integral.
def degree (t : Tape) := t.length-1

def hom (n d : ℤ) : Tape → ℤ
  | [] => 0
  | c::t => c*d^t.length + n*hom n d t

theorem scaling (n d k : ℤ) (t : Tape) :
    hom (k*n) (k*d) t=k^degree t*hom n d t := by
  induction t with
  | nil => simp [hom]
  | cons a t ih =>
    cases t with
    | nil => simp [hom,degree]
    | cons b t =>
      rw [hom,ih,hom.eq_2 n d a (b::t),mul_pow]
      simp only [degree,List.length_cons,Nat.add_sub_cancel,pow_succ]
      ring

theorem plain (x : ℤ) (t : Tape) : hom x 1 t=value x t := by
  induction t with
  | nil => rfl
  | cons a t ih => rw [hom,value,one_pow,mul_one,ih]

theorem scaled (x d : ℤ) (t : Tape) : hom (x*d) d t=d^degree t*value x t := by
  simpa only [mul_one,plain,mul_comm d x] using scaling x 1 d t

theorem preserve_hom {n d x y p : ℤ} (l : n ≡ x [ZMOD p]) (r : d ≡ y [ZMOD p])
    (t : Tape) : hom n d t ≡ hom x y t [ZMOD p] := by
  induction t with
  | nil => exact Int.ModEq.refl _
  | cons a t ih => exact ((r.pow _).mul_left a).add (l.mul ih)

theorem monic_reduction (n : ℤ) : hom n 0 count16=n^16 := by
  norm_num [count16,hom]
  ring

theorem top_degree : degree count16=16 := by decide

theorem reduced_integral {n d a : ℤ} (cop : n.gcd d=1)
    (h : hom n d count16=d^16*a) : d∣n := by
  have dv : d ∣ hom n d count16 := by
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (16:ℕ)≠0)) _
  have low : d ≡ 0 [ZMOD d] := by rw [Int.modEq_iff_dvd,zero_sub];simp
  have r := (preserve_hom (Int.ModEq.refl _) low count16).dvd_iff.mp dv
  rw [monic_reduction,←Int.natAbs_dvd_natAbs,Int.natAbs_pow] at r
  have clean : Nat.Coprime d.natAbs (n.natAbs^16) := by
    rw [Int.gcd_eq_natAbs] at cop
    exact (Nat.coprime_iff_gcd_eq_one.mpr cop).symm.pow_right _
  have e := clean.gcd_eq_one
  rw [Nat.gcd_eq_left r] at e
  rw [←Int.natAbs_dvd_natAbs,e]
  exact one_dvd _

theorem integral {n d a : ℤ} (g : 0<n.gcd d)
    (h : hom n d count16=d^16*a) : d∣n := by
  let c : ℤ := ↑(n.gcd d)
  let u := n/c
  let v := d/c
  have nz : c≠0 := by unfold c;omega
  have i : c*u=n := Int.mul_ediv_cancel' (Int.gcd_dvd_left n d)
  have j : c*v=d := Int.mul_ediv_cancel' (Int.gcd_dvd_right n d)
  have e : hom u v count16=v^16*a := by
    rw [←i,←j,scaling,top_degree,mul_pow,mul_assoc] at h
    exact mul_left_cancel₀ (pow_ne_zero 16 nz) h
  have y := reduced_integral (Int.gcd_div_gcd_div_gcd g) e
  rw [←i,←j]
  exact mul_dvd_mul_left c y

end Window.FixedPair
