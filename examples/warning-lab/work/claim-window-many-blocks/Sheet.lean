import Blocks
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u r d t x j : ℕ}

def sheet (n m : ℕ) := ∑ i ∈ range m, reciprocal i * signed n (2*i)
def width (u : ℕ) := 2^(u-1)
def patch (u d r x : ℕ) :=
  ∑ i ∈ range r, reciprocal (width u*d+i)*chunk u d (2*i) x
def whole (u a x : ℕ) := skipped u a x*highWave u (u-1) x a
def past (u d x : ℕ) := ∑ a ∈ range d, signed (x-1) a*whole u a x
def total (u d r x : ℕ) :=
  past u d x + signed (x-1) d * (skipped u d x * patch u d r x)

theorem twice_width (h : 1≤u) : 2*width u=2^u := by
  rw [width,←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel h]

theorem signed_even (n j : ℕ) : signed n (2*j)=(K.choose n (2*j):R) := by
  rw [signed,pow_mul,neg_one_sq,one_pow,one_mul,choose_eq]

theorem sheet_count (n m : ℕ) :
    (ways n (2*m+1):R) = ((n+1:ℕ):R)*sheet n (m+1) := by
  induction m with
  | zero =>
    have z : reciprocal 0 = 1 := by simpa [O] using odd_inv 0
    simp [sheet,signed,z,one_count]
  | succ m ih =>
    let j := m+1
    have step : (K.choose n (2*j):R)+(K.choose n (2*j+1):R) =
        ((n+1:ℕ):R)*(reciprocal j*(K.choose n (2*j):R)) := by
      have h := congrArg (fun z : ℕ => (z:R)) (adjacent n (2*j))
      push_cast at h
      have odd := odd_inv j
      unfold O at odd
      push_cast
      linear_combination reciprocal j * h -
        ((K.choose n (2*j):R)+(K.choose n (2*j+1):R))*odd
    rw [increment,show 2*(m+1) = 2*m+1+1 by omega,increment n (2*m+1)]
    change ((ways n (2*m+1) + K.choose n (2*j) + K.choose n (2*j+1):ℕ):R) = _
    rw [Nat.cast_add,Nat.cast_add,add_assoc,step,ih,←mul_add,sheet,sheet,
      sum_range_succ _ j,signed_even]

theorem sheet_piece (h : 1≤u) (pos : 0 < x) (d : ℕ) (limit : r≤width u) :
    sheet (row u x) (width u*d+r) = sheet (row u x) (width u*d)+
      signed (x-1) d * (skipped u d x*patch u d r x) := by
  rw [sheet,sheet,sum_range_add,patch,mul_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i lo
  have small := Nat.mul_lt_mul_of_pos_left ((mem_range.mp lo).trans_le limit)
    (by decide : 0<2)
  rw [twice_width h] at small
  rw [mul_add 2,←mul_assoc 2 (width u),twice_width h,
      run_chunk pos _ small,through_blocks pos]
  ring

theorem full_patch (h : 1≤u) (d x : ℕ) :
    patch u d (width u) x=highWave u (u-1) x d := by
  simp only [patch,width,chunk,highWave,wave,Nat.sub_add_cancel h]

theorem sheet_past (h : 1≤u) (pos : 0 < x) (d : ℕ) :
    sheet (row u x) (width u*d)=past u d x := by
  induction d with
  | zero => simp [past,sheet]
  | succ d ih =>
    rw [Nat.mul_succ,sheet_piece h pos d le_rfl,ih,full_patch h,past,past,sum_range_succ,whole]

theorem read_blocks (hi : 1≤u) (pos : 0 < x) (d : ℕ) (low : 0 < r) (cap : r≤width u) :
    (count u d r x:R) = 2^u*x*total u d r x := by
  let m := width u*d+r-1
  have eq : size u d r=2*m+1 := by
    unfold size m
    rw [←twice_width hi,mul_assoc]
    omega
  rw [count,eq,sheet_count,show m+1=width u*d+r by unfold m;omega,
      sheet_piece hi pos d cap,sheet_past hi pos,row_next _ pos,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,total]

theorem patch_step (hi : 1≤u) (base : 2^t*j=width u*d) (x i : ℕ) :
    patch u d (2^t*(i+1)) x=patch u d (2^t*i) x +
       chunk u d (2^(t+1)*i) x * highWave u t x (j+i) := by
  unfold patch chunk highWave wave
  rw [Nat.mul_succ,sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  have e : 2^(t+1)*j=2^u*d := by
    rw [Nat.pow_succ',mul_assoc,base,←mul_assoc,twice_width hi]
  rw [Nat.mul_add 2,←mul_assoc 2 (2^t),←Nat.pow_succ',run_split,
      mul_add _ j i,mul_add _ j i,base,e,add_assoc]
  ring

end Window.Many
