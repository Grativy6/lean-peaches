import FirstOrder
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u t d r i g v a x y : ℕ}

structure Edge (u t d g i v : ℕ) : Prop where
  odd : Odd i
  inside : i≤d
  fits : d≤2^(g+1)
  price : HasDepth (bill d i) v
  room : 2*t+g≤2*u-2+v

theorem LaneAt.odd (X : LaneAt g i x) (o : Odd i) : Odd x := by
  have h := X.2.of_dvd (show 2∣2^(g+1) from Nat.pow_dvd_pow _ (by omega : 1≤g+1))
  exact Nat.odd_iff.mpr (Eq.trans h (Nat.odd_iff.mp o))

theorem Edge.deep (hi : t+3≤u) (b : Edge u t d g i v) (a : ℕ) :
    ∃ c : R, ∀ x, LaneAt g i x → ∃ f : R,
      (bill d i:R)*whole u a x=2^(2*t+g)*(c+2*f) := by
  have price := (cast_dvd _ _).mpr b.price.1
  have base : (2:R)^(2*t+g) ∣ (bill d i:R)*whole u a i := by
    apply dvd_trans (pow_dvd_pow _ b.room)
    rw [pow_add,mul_comm]
    exact mul_dvd_mul price (whole_high (by omega) a b.odd)
  obtain ⟨c,C⟩ := base
  refine ⟨c,fun x X => ?_⟩
  have q : (2:R)^(2*t+g+1) ∣ (bill d i:R)*(whole u a x-whole u a i) := by
    have sz : 2*t+g+1≤v+((2*u-3)+(g+1)) := by have := b.room;omega
    apply dvd_trans (pow_dvd_pow _ sz)
    rw [pow_add,pow_add (2:R) (2*u-3)]
    exact mul_dvd_mul price (dvd_trans (mul_dvd_mul_left _ (lane_factor X))
      (whole_shift (by omega) a (X.odd b.odd) b.odd))
  obtain ⟨z,Z⟩ := q
  refine ⟨z,?_⟩
  rw [pow_succ] at Z
  linear_combination Z+C

theorem mixed_product (S M N J K A B H P a b c : R)
    (one : M=S*P*(a+2*b)) (two : P*(J-K)=H*(c+2*A))
    (three : M-N=S*2*H*B) :
    ∃ d : R, J*M-K*N=S*H*(a*c+2*d) := by
  refine ⟨a*A+b*(c+2*A)+K*B,?_⟩
  linear_combination (J-K)*one+S*(a+2*b)*two+K*three

theorem Edge.prior (hi : t+3≤u) (b : Edge u t d g i v) (a : ℕ) (lt : a<d) :
    ∃ c : R, ∀ x y, LaneAt g i x → LaneAt g i y →
      ∃ z : R, (bill d i:R)*(signed (x-1) a*whole u a x - signed (y-1) a*whole u a y)=
      2^(2*t)*((x:R)-y)*(c+2*z) := by
  obtain ⟨f,F⟩ := b.deep hi a
  obtain ⟨s,S⟩ := stable_signed b.odd.pos (lt.trans_le b.fits)
  refine ⟨f*s,fun x y X Y => ?_⟩
  obtain ⟨j,J⟩ := F x X
  obtain ⟨m,M⟩ := S x y X Y
  have l := whole_shift (by omega : 3≤u) a (X.odd b.odd) (Y.odd b.odd)
  have eq : (2:R)^(2*t)*2*((x:R)-y)∣
      (bill d i:R)*whole u a x-(bill d i:R)*whole u a y := by
    rw [←mul_sub,←pow_succ]
    exact dvd_mul_of_dvd_right (dvd_trans (mul_dvd_mul_right
      (pow_dvd_pow _ (by omega : 2*t+1≤2*u-3)) _) l) _
  obtain ⟨k,K⟩ := eq
  rw [pow_add] at J
  rw [mul_sub,mul_left_comm (bill d i:R) (signed (x-1) a),
    mul_left_comm (bill d i:R) (signed (y-1) a)]
  exact mixed_product _ _ _ _ _ _ _ _ _ _ _ _ J M K

theorem uniform_past (hi : t+3≤u) (b : Edge u t d g i v) :
    ∃ c : R, ∀ x y, LaneAt g i x → LaneAt g i y →
      ∃ z : R, (bill d i:R)*(past u d x - past u d y)=
      2^(2*t)*((x:R)-y)*(c+2*z) := by
  choose! f F using b.prior hi
  refine ⟨∑ a ∈ range d, f a,fun x y X Y => ?_⟩
  choose! g G using fun a (ha : a<d) => F a ha x y X Y
  refine ⟨∑ a ∈ range d, g a,?_⟩
  rw [past,past,←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i l => G i (mem_range.mp l)

theorem common_rate (h : Regular u t r) (b : Edge u t d g i v) :
    ∃ c : R, ∀ x y, LaneAt g i x → LaneAt g i y →
      ∃ z : R, (bill d i:R)*((left u d r x y:R)-left u d r y x)=
      2^(u+2*t)*((x:R)-y)*(c+2*z) := by
  obtain ⟨f,sm,o,F⟩ := h.blocks d
  obtain ⟨c,C⟩ := uniform_past h.high b
  refine ⟨c+1,fun x y X Y => ?_⟩
  obtain ⟨z,Z⟩ := C x y X Y
  obtain ⟨w,⟨l,L⟩,W⟩ := linear_here b.fits b.odd.pos b.inside X Y o sm
  have v : (bill d i:R)*(total u d r x-total u d r y)=
      2^(2*t)*((x:R)-y)*(c+1+2*(z+l)) := by
    rw [F,F y]
    linear_combination Z + (2:R)^(2*t)*W+(2:R)^(2*t)*((x:R)-y)*L
  have hi : 1≤u := by have := h.high;omega
  have ox := X.odd b.odd
  have oy := Y.odd b.odd
  obtain ⟨p,P⟩ := (Block.One.ofOdd ox).mul (Block.One.ofOdd oy)
  refine ⟨z+l+p*(c+1+2*(z+l)),?_⟩
  rw [left,left,Nat.cast_mul,Nat.cast_mul,read_blocks hi ox.pos _ h.pos h.cap,
    read_blocks hi oy.pos _ h.pos h.cap,pow_add]
  linear_combination (2:R)^u*x*y*v +
    (2:R)^u*2^(2*t)*((x:R)-y)*(c+1+2*(z+l))*P

end Window.Many
