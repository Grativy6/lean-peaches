import LocalRate
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u t r d g i x y v : ℕ}

structure Regular (u t r : ℕ) : Prop where
  high : t+3≤u
  depth : HasDepth r t
  cap : r≤width u

theorem Regular.pos (h : Regular u t r) : 0 < r := by
  by_contra! z
  exact h.depth.2 (by rw [show r=0 by omega];exact dvd_zero _)

theorem Regular.blocks (h : Regular u t r) (d : ℕ) :
    ∃ f, Smooth f ∧ (∀ x, Block.One (f x)) ∧ ∀ x, total u d r x=
      past u d x+2^(2*t)*(signed (x-1) d*f x) := by
  obtain ⟨f,sm,o,F⟩ := normal_tail h.high h.depth h.cap d
  refine ⟨f,sm,o,fun x => ?_⟩
  change past u d x+signed (x-1) d*endpiece u d r x=_
  rw [F,mul_left_comm]

structure Near (u t d g i v : ℕ) : Prop where
  pos : 0 < i
  inside : i≤d
  fits : d≤2^(g+1)
  price : HasDepth (bill d i) v
  room : 2*t+1+g≤2*u-2+v

theorem total_shift (h : Regular u t r) (b : Near u t d g i v)
    (ox : Odd x) (oy : Odd y) (X : LaneAt g i x) (Y : LaneAt g i y) :
    ∃ z : R, Block.One z ∧
      (bill d i:R)*(total u d r x-total u d r y)=2^(2*t)*((x:R)-y)*z := by
  obtain ⟨f,sm,o,F⟩ := h.blocks d
  obtain ⟨c,oc,C⟩ := linear_here b.fits b.pos b.inside X Y o sm
  have u0 := h.high
  obtain ⟨a,A⟩ := past_error (by omega : 3≤u) b.fits ox oy _ v (2*t+1)
    ((cast_dvd _ _).mpr b.price.1) (by omega) b.room
  refine ⟨_,oc.add (dvd_mul_right 2 a),?_⟩
  rw [F,F y]
  rw [pow_succ] at A
  linear_combination A + (2:R)^(2*t)*C

def left (u d r x y : ℕ) := y*count u d r x

theorem raw_shift (h : Regular u t r) (b : Near u t d g i v)
    (ox : Odd x) (oy : Odd y) (X : LaneAt g i x) (Y : LaneAt g i y) :
    ∃ z : R, Block.One z ∧
      (bill d i:R)*((left u d r x y:R)-left u d r y x)=
        2^(u+2*t)*((x:R)-y)*z := by
  have lo : 1≤u := by have := h.high;omega
  obtain ⟨z,oz,H⟩ := total_shift h b ox oy X Y
  refine ⟨_,((Block.One.ofOdd ox).mul (Block.One.ofOdd oy)).mul oz,?_⟩
  rw [left,left,Nat.cast_mul,Nat.cast_mul,read_blocks lo ox.pos _ h.pos h.cap,
    read_blocks lo oy.pos _ h.pos h.cap,pow_add]
  linear_combination (2:R)^u*x*y*H

theorem charges {p m : ℕ} (d : HasDepth m v) (x : R) :
    (2:R)^(p+v)∣(m:R)*x ↔ (2:R)^p∣x := by
  obtain ⟨a,o,rfl⟩ := depth_form d
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_comm p v,pow_add,mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ two_ne),mul_comm (a:R),(Block.One.ofOdd o).cancel]

theorem resolution (h : Regular u t r) (b : Near u t d g i v)
    (ox : Odd x) (oy : Odd y) (X : LaneAt g i x) (Y : LaneAt g i y)
    {p j : ℕ} (pay : p+v=u+2*t+j) :
    left u d r x y ≡ left u d r y x [MOD 2^p] ↔ x≡y [MOD 2^j] := by
  obtain ⟨z,oz,H⟩ := raw_shift h b ox oy X Y
  rw [←cast_same,←cast_same,←charges b.price,pay,H,pow_add (2:R) (u+2*t),
    mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ two_ne),oz.cancel]

theorem exact_at (h : Regular u t r) (b : Near u t d g i v)
    (ox : Odd x) (oy : Odd y) (X : LaneAt g i x) (Y : LaneAt g i y)
    {p j : ℕ} (pay : p+v=u+2*t+j) :
    splitAtBit (left u d r x y) (left u d r y x) p ↔ splitAtBit x y j := by
  rw [splitAtBit,splitAtBit,resolution h b ox oy X Y pay,
      resolution h b ox oy X Y (show p+1+v=u+2*t+(j+1) by omega)]

end Window.Many
