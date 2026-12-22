import Arithmetic6

noncomputable section
namespace Six
open Polynomial Finset

-- Each row handles all n = t + 15u, for arbitrary integer u. Express the
-- cubic term in the integer-valued basis (u^3-u)/3 to keep integer vectors.
abbrev T := Fin 15
def delta (u : ℤ) := (u^3-u)/3
theorem delta_eq (u : ℤ) : 3*delta u = u^3-u := by
  have h : (u^3-u)%3=0 := by
    have q : u ≡ u%3 [ZMOD 3] := by unfold Int.ModEq;omega
    rw [Int.sub_emod,(q.pow 3).eq]
    have e : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
    rcases e with e|e|e <;> rw [e] <;> decide
  unfold delta
  omega

structure Patch where
  a : ℤ
  c : ℤ
  h : ℤ
  ea : ℕ
  ec : ℕ
  eh : ℕ
  b0 : E
  b1 : E
  b2 : E
  b3 : E
  b4 : E

namespace Patch
open E

def form (w : Patch) (u : ℤ) : E :=
  plus w.b0 (plus (scale u w.b1) (plus (scale (u^2) w.b2)
    (plus (scale (delta u) w.b3) (scale (u^4) w.b4))))

def twice (a : ℤ) (p : E) := linear a (linear a p)
def fourth (a : ℤ) (p : E) := twice a (twice a p)
def den (w : Patch) (p : E) := fourth w.a (fourth w.c p)
def top (w : Patch) : E := fourth w.h (E.const 1)

def Checks (w : Patch) (t : ℤ) : Prop :=
  f w.a = 45*2^w.ea ∧ f w.c = 45*2^w.ec ∧ f w.h = 45*2^w.eh ∧
  w.ea+w.ec ≤ 39 ∧
  w.den w.b0 = scale (2^26) (fourth t w.top) ∧
  w.den (plus (scale 3 w.b1) (scale (-1) w.b3)) =
    scale (180*2^26) (linear t (twice t w.top)) ∧
  w.den w.b2 = scale (1350*2^26) (twice t w.top) ∧
  w.den w.b3 = scale (40500*2^26) (linear t w.top) ∧
  w.den w.b4 = scale (50625*2^26) w.top

instance (w : Patch) (t : ℤ) : Decidable (w.Checks t) := by unfold Checks; infer_instance

theorem den_at (w : Patch) (z : D) (hz : f z = 0) (p : E) :
    (w.den p).ev z = ((w.a-z)*(w.c-z))^4 * p.ev z := by
  simp only [den,fourth,twice,ev_linear z hz]
  ring

theorem top_at (w : Patch) (z : D) (hz : f z = 0) :
    w.top.ev z = (w.h-z)^4 := by
  simp only [top,fourth,twice,ev_linear z hz,ev_const]
  push_cast
  ring

private theorem combine (a b c d e m r s u v : D)
    (h0 : m*a = 2^26*r^4*s) (h1 : m*(3*b + -1*d) = 180*2^26*r^3*s)
    (h2 : m*c = 1350*2^26*r^2*s) (h3 : m*d = 40500*2^26*r*s)
    (h4 : m*e = 50625*2^26*s) (hv : 3*v = u^3-u) :
    m*(a + (u*b + (u^2*c + (v*d + u^4*e)))) = 2^26*(r+15*u)^4*s := by
  apply mul_left_cancel₀ (show (3:D) ≠ 0 by norm_num)
  linear_combination 3*h0 + u*h1 + 3*u^2*h2 + u^3*h3 + 3*u^4*h4 + m*d*hv

theorem value (w : Patch) (t u : ℤ) (ok : w.Checks t) (z : D) (hz : f z = 0) :
    ((w.a-z)*(w.c-z))^4 * aeval z (w.form u).poly =
      2^26*((↑(t+15*u : ℤ):D)-z)^4*(w.h-z)^4 := by
  obtain ⟨_,_,_,_,h0,h1,h2,h3,h4⟩ := ok
  replace h0 := congrArg (fun x => E.ev x z) h0
  replace h1 := congrArg (fun x => E.ev x z) h1
  replace h2 := congrArg (fun x => E.ev x z) h2
  replace h3 := congrArg (fun x => E.ev x z) h3
  replace h4 := congrArg (fun x => E.ev x z) h4
  simp only [at_poly,form,den_at w z hz,ev_scale,ev_plus,twice,fourth,ev_linear z hz,
    top_at w z hz] at h0 h1 h2 h3 h4 ⊢
  push_cast at h0 h1 h2 h3 h4 ⊢
  rw [show (t:D)+15*u-z=t-z+15*u by ring]
  apply combine
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · exact_mod_cast delta_eq u

-- Take the product of the six root identities. The factors of 45 cancel.
theorem pure (w : Patch) (t u : ℤ) (ok : w.Checks t) (e : ℕ)
    (he : f (t+15*u) = 45*2^e) : Pure (w.form u).poly := by
  obtain ⟨r,hr,_⟩ := padic_split
  have prod := prod_congr (s₁:=univ) (s₂:=univ) rfl
    (fun i _ => w.value t u ok _ (root_at r hr i))
  rw [prod_mul_distrib,prod_pow,prod_mul_distrib,←product_eq _ hr,←product_eq _ hr,
    ←prod_at _ hr,prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow,prod_pow,←product_eq _ hr,←product_eq _ hr] at prod
  have cast (x : ℤ) (a : ℕ) (h : f x = 45*2^a) : f (x:D) = 45*2^a := by
    unfold f at *
    exact_mod_cast h
  rw [cast _ _ ok.1,cast _ _ ok.2.1,cast _ _ he,cast _ _ ok.2.2.1] at prod
  let d := 156 + 4*(e+w.eh) - 4*(w.ea+w.ec)
  have bound := ok.2.2.2.1
  have de : (w.ea+w.ec)*4+d=26*6+e*4+w.eh*4 := by unfold d; omega
  have pe : (2:D)^(w.ea*4) * 2^(w.ec*4) * 2^d = 2^(26*6) * 2^(e*4) * 2^(w.eh*4) := by
    rw [←pow_add,←pow_add,←pow_add,←pow_add,←Nat.add_mul,de]
  refine ⟨d,?_⟩
  apply Int.cast_injective (α:=D)
  rw [Int.cast_pow,Int.cast_ofNat]
  apply mul_left_cancel₀ (show ((45*2^w.ea:D)*(45*2^w.ec))^4 ≠ 0 by norm_num)
  rw [prod]
  simp only [pow_mul] at pe
  linear_combination -(45:D)^8 * pe

end Patch
end Six
