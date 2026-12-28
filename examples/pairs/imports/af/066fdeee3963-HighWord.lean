import TurnResults

/- The previous address certificate gives 8,209 digits. Substitution
   in the polynomial at this center earns twelve more. -/
namespace ExtraRun
open Window.K Window.Warning Window.Warning.Lift Window.Turn
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def slope (x y : ℤ) : Tape → ℤ
  | [] => 0
  | _::as => value y as + x*slope x y as

theorem divided (x y : ℤ) (as : Tape) :
    value x as-value y as=(x-y)*slope x y as := by
  induction as with
  | nil => simp [value,slope]
  | cons a rest ih =>
    rw [value,value,slope]
    linear_combination x*ih

theorem near {x y d : ℤ} (close : x ≡ y [ZMOD d]) (as : Tape) :
    slope x y as ≡ slope y y as [ZMOD d] := by
  induction as with
  | nil => exact Int.ModEq.refl _
  | cons a rest ih =>
    rw [slope,slope]
    exact (Int.ModEq.refl _).add (close.mul ih)

def evaluateAt (n : ℕ) := value (shift 16 n) eighth
def gradient (m : ℕ) := 2*slope (shift 16 m) (shift 16 m) eighth

theorem losses : ∀ i : Fin (2^4), gradient (seed8205 i)%8192=4096 := by
  decide +kernel

theorem inherits {n m d : ℕ} (enough : 13≤d)
    (addr : n ≡ m [MOD 2^d]) (loss : gradient m%8192=4096) :
    evaluateAt n ≡ evaluateAt m [ZMOD (2:ℤ)^(d+12)] := by
  have hi : (n:ℤ) ≡ m [ZMOD (2:ℤ)^d] := by
    unfold Int.ModEq
    have v := congrArg (fun x : ℕ => (x:ℤ)) (show n%2^d=m%2^d from addr)
    push_cast at v
    exact v
  have lo : (n:ℤ) ≡ m [ZMOD 8192] := hi.of_dvd (pow_dvd_pow (2:ℤ) enough)
  have eq : shift 16 n ≡ shift 16 m [ZMOD 8192] :=
    ((lo.mul_left _).sub (Int.ModEq.refl _)).add (Int.ModEq.refl _)
  have der : 2*slope (shift 16 n) (shift 16 m) eighth % 8192=4096 :=
    Eq.trans (Int.ModEq.mul_left 2 (near eq eighth)) loss
  have pay : (2:ℤ)^12 ∣ 2*slope (shift 16 n) (shift 16 m) eighth := by
    change (4096:ℤ)∣_
    omega
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,evaluateAt,evaluateAt,divided,pow_add]
  have money := mul_dvd_mul (Int.modEq_iff_dvd.mp hi.symm) pay
  convert money using 1
  unfold shift
  ring

def count := 8285
def word (i : Fin 16) := (((2:ℤ)^64 * evaluateAt (seed8205 i) - 1) % 2^count).toNat

theorem bound (i : Fin 16) : word i < 2^count := by
  unfold word
  apply (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr
  push_cast
  exact Int.emod_lt_of_pos _ (by positivity)

theorem residue {n b : ℕ} (h : Later n) (e : ways n 16=2^b) :
    root b 64 % 2^count = word (branch 4 n) := by
  let i := branch 4 n
  have known := (sixteen_next n h.1 h.2).2.2.2.2
  have small := (valid8205 i).2.1
  have cls : n ≡ seed8205 i [MOD 2^8209] :=
    known.trans (Nat.mod_eq_of_lt small).symm
  have ext := inherits (by decide) cls (losses i)
  have fixed := square_root_signal (beyond h.1 h.2).2 e (fixed_room h)
  have eq : (root b 64:ℤ)=(2:ℤ)^64*evaluateAt n-1 := by unfold evaluateAt;omega
  have out := (ext.mul_left' (c:=(2:ℤ)^64)).sub_right 1
  rw [←pow_add] at out
  have clean : (root b 64:ℤ) % 2^count = ((2:ℤ)^64 * evaluateAt (seed8205 i) - 1) % 2^count := by
    rw [eq]
    exact out
  have cast : ((root b 64%2^count:ℕ):ℤ) = ((2:ℤ)^64 * evaluateAt (seed8205 i) - 1) % 2^count :=
    by push_cast;exact clean
  unfold word
  rw [show branch 4 n=i from rfl,←cast,Int.toNat_natCast]

end ExtraRun
