import StripGroup
import TotalCopies

noncomputable section
namespace Stripes.Stride
open Finset Slide Phase Density Frequency Mass

variable {b m L w R H J e z n g D v t a : ℕ}

structure Strip (b m L w R H J e z n g D v : ℕ) : Prop where
  read : Limits b m L w R J H e z n g v
  start : ∀ t ≤ 2^L, Mass.Start (row b m t) b D g R

theorem sample_size (b m L : ℕ) (low : L ≤ m) (pos : 1 ≤ m) :
    2*((2*(6*b+2)+2)*m+(m+L+1)) < 2^(Slide.gap b m) := by
  have large : 2*(2*(6*b+2)+5) < 2^(extra b) := by
    have previous := Nat.lt_two_pow_self (n:=extra b-2)
    have lower : 50+2*(3*b+5) ≤ extra b := by unfold extra tests;omega
    have step : 2^(extra b)=2^(extra b-2)*4 := by
      rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
    omega
  have second : m < 2^Density.bits m := Nat.lt_log2_self
  rw [Slide.gap,pow_add]
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_lt_of_le large second.le (Nat.two_pow_pos _))
  nlinarith

theorem setup (room : reserve b m^2 < m) (small : w ≤ L)
    (width : L+w+8*reserve b m ≤ m) :
    ∃ R H J e z n g D v, Strip b m L w R H J e z n g D v := by
  let g := Slide.gap b m
  let e := reserve b m
  let n := 6*b+2
  let R := m+L+1
  let H := (2*n+2)*m
  let c := (b+1).factorial
  let D := horizon b+c+(b+1)*g
  have enough : L+w+8*e ≤ m := width
  have length : 50 ≤ g := by unfold g Slide.gap extra;omega
  have cap : (b+3)*g=b*g+3*g := by ring
  have fees : e=100+c+(b+1)*horizon b+(slopeOrder b).natAbs+b+1+(b+3)*g := rfl
  have lt : 100 ≤ e := by omega
  have big : e^2 < m := room
  have upper : 100*e ≤ m := by nlinarith
  have mult : (b+1)*g=b*g+g := by ring
  have low : D ≤ e := by
    have := Nat.mul_le_mul_right (horizon b) (show 1 ≤ b+1 by omega)
    unfold D
    omega
  have h : Limits b m L w R (H+R) H e (m-(w+3*e)) n g (b+1+g*b) := by
    refine ⟨small,width,rfl,rfl,rfl,by omega,rfl,
      sample_size _ _ _ (by omega) (by omega),rfl,?_,?_,?_,lt,upper⟩
    · rw [mul_comm g b];omega
    · omega
    · omega
  obtain ⟨fits,rules⟩ := automatic_scale b g c length Nat.lt_two_pow_self m
    (lt_of_le_of_lt (Nat.pow_le_pow_left low 2) big)
  refine ⟨_,_,_,_,_,_,_,D,_,h,?_⟩
  intro t bound
  have top : row b m t < 2^R := by
    rw [h.cap,pow_succ,pow_add,row]
    have first := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m L)
    rw [pow_add] at first
    have := Nat.mul_le_mul_left (2^m) bound
    omega
  have early : tri D+3*R < 2^g := by
    have amount : tri D ≤ D^2 := by
      unfold tri
      have base : 4 ≤ D := rules.1
      have : D*(D+1) ≤ 2*D^2 := by nlinarith
      omega
    have high := h.high
    have := (Stride.price h).1
    have := Nat.pow_le_pow_left low 2
    unfold R at *
    omega
  exact start_of_scale rules (by rw [row,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fits])
    (by unfold R;omega) top early

theorem charge (ctx : Strip b m L w R H J e z n g D v) (low : t ≤ 2^L)
    (mem : a ∈ addresses b m g R t) : Reading b m R J H a t := by
  have start := ctx.start t low
  have top := start.fits
  obtain ⟨large,inside,i,ge,hit⟩ := seed_of_charge start mem
  have high := ctx.read.high
  have short : J < a := by omega
  have cap := (Nat.log_mono_right top.le).trans (Nat.log_pow (by decide) R).le
  have small := (Nat.log_mono_right inside).trans cap
  have rule := Seeds.seed_precision (start.depth.trans (start.time.trans ge)) hit
  have above := ctx.read.length
  refine ⟨short,inside,top,Slide.truncate short inside cap (by omega) ?_⟩
  exact rule.of_le (by omega)

end Stripes.Stride
