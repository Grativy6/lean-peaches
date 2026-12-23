import Blind19
namespace Window.Nineteen
open Window.Fold Window.PrimeBand Window.Growing Window.K

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

def matchesAt (d n : ℕ) := ways n 16 ≡ 2^1031 [MOD 19^(d+3)]

structure Route where
  a : ℕ
  u : ℤ
  small : a<19
  first : curve.read a ≡ view 1031 [ZMOD 19]
  good : u*curve.slope a ≡ 1 [ZMOD 19]

def west : Route := ⟨11,4,by decide,by decide +kernel,by decide +kernel⟩
def east : Route := ⟨15,15,by decide,by decide +kernel,by decide +kernel⟩

namespace Route

variable (r : Route)

def tail (x : ℤ) := (curve.g+19*rest r.a (19*x) curve.t)*x^2
def zoom (x : ℤ) := curve.slope r.a*x+19*r.tail x
def goal : ℤ := (view 1031-curve.read r.a)/19
def key (d : ℕ) := solve r.u r.zoom r.goal d
def word (d : ℕ) := (5:ℤ)+19*(r.a+19*r.key d)
def row (d : ℕ) := (r.word d%(19:ℤ)^(d+2)).toNat

theorem close : Near 19 (curve.slope r.a) r.u r.zoom := by
  refine ⟨r.good,0,r.tail,?_,?_⟩
  · intro q x y e
    have h := stable_rest (r.a:ℤ) curve.t (e.mul_left 19)
    exact ((h.mul_left 19).add_left _).mul (e.pow 2)
  · intro x;rw [zoom,zero_add]

theorem expand_local (x : ℤ) :
    curve.read (r.a+19*x)=curve.read r.a+19*r.zoom x := by
  rw [curve.linear,zoom,tail]
  change curve.read r.a+curve.slope r.a*(19*x)+
      (curve.g+19*rest r.a (19*x) curve.t)*(19*x)^2=_
  ring

theorem solve_local (x : ℤ) (d : ℕ) :
    curve.read (r.a+19*x) ≡ view 1031 [ZMOD (19:ℤ)^(d+1)] ↔
    x ≡ r.key d [ZMOD (19:ℤ)^d] := by
  have above : view 1031=curve.read r.a+19*r.goal := by
    rw [goal,Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp r.first),add_sub_cancel]
  have h : r.zoom (r.key d) ≡ r.goal [ZMOD (19:ℤ)^d] := r.close.solves _ _
  rw [expand_local,above,pow_succ']
  constructor
  · intro e
    have q := Int.ModEq.mul_left_cancel' (by decide : (19:ℤ)≠0)
      (Int.ModEq.add_left_cancel' _ e)
    exact (r.close.exact _).mp (q.trans h.symm)
  · intro e
    exact (((r.close.exact d).mpr e).trans h).mul_left'.add_left _

theorem row_cast (d : ℕ) :
    (r.row d:ℤ)=r.word d%(19:ℤ)^(d+2) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem row_small (d : ℕ) : r.row d<19^(d+2) := by
  have h : (r.row d:ℤ)<(19:ℤ)^(d+2) := by
    rw [row_cast]
    exact Int.emod_lt_of_pos _ (by positivity)
  exact_mod_cast h

theorem row_eq (d : ℕ) : (r.row d:ℤ) ≡ r.word d [ZMOD (19:ℤ)^(d+2)] := by
  rw [row_cast]
  exact Int.emod_emod _ _

theorem local_words (d : ℕ) (n : ℕ) :
    n ≡ r.row d [MOD 19^(d+2)] ↔
    ∃ i, n=5+19*i ∧ i%19=r.a ∧
        curve.read i ≡ view 1031 [ZMOD (19:ℤ)^(d+1)] := by
  rw [←Int.natCast_modEq_iff]
  push_cast
  have eq := r.row_eq d
  constructor
  · intro h
    have v := h.trans eq
    rw [word,pow_succ' _ (d+1)] at v
    have n5 := v.of_dvd (dvd_mul_right _ _)
    have split : n=5+19*(n/19) := by
      rw [Int.modEq_iff_dvd] at n5
      omega
    have q : ((n:ℤ))=5+19*((n/19:ℕ):ℤ) := by omega
    rw [q] at v
    have t := Int.ModEq.mul_left_cancel' (by decide : (19:ℤ)≠0)
      (Int.ModEq.add_left_cancel' _ v)
    have r1 := t.of_dvd (dvd_pow_self 19 (Nat.succ_ne_zero d))
    have a := r.small
    have low : n/19%19=r.a := by rw [Int.modEq_iff_dvd] at r1;omega
    refine ⟨_,split,low,?_⟩
    have dec : ((n/19:ℕ):ℤ)=r.a+19*((n/19/19:ℕ):ℤ) := by omega
    rw [dec,pow_succ'] at t
    rw [dec,solve_local]
    exact Int.ModEq.mul_left_cancel' (by decide) (Int.ModEq.add_left_cancel' _ t)
  · rintro ⟨i,rfl,h,v⟩
    have dec : (i:ℤ)=r.a+19*((i/19:ℕ):ℤ) := by omega
    rw [dec,solve_local] at v
    apply Int.ModEq.trans _ eq.symm
    push_cast
    rw [dec,word,pow_succ',pow_succ']
    exact (v.mul_left'.add_left _).mul_left'.add_left _

end Route
end Window.Nineteen
