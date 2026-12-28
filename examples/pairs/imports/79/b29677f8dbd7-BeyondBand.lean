import AfterHalfway

namespace Beyond
open Finset Window.K Window.Warning Window.Center
set_option maxHeartbeats 2000000

-- A movable reference point. The horizontal displacement is u.
def quiet (a u : ℕ) :=
  256*a^2*1024^a*121^u < ((3*a).choose a)^2 * 27^a * 12^u

-- Reach rightwards in a fixed column. Each step costs a factor of at least 16/11.
theorem rightward (a u : ℕ) (room : 5*u≤a) :
    16^u*(3*a).choose a ≤ 11^u*(3*a+u).choose a := by
  induction u with
  | zero => simp
  | succ u ih =>
    have step := Nat.choose_mul_succ_eq (3*a+u) a
    have d : 16*(3*a+u+1-a) ≤ 11*(3*a+u+1) := by omega
    have r : 16*(3*a+u).choose a ≤ 11*(3*a+u+1).choose a := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0<3*a+u+1-a)
      calc
        _ = (3*a+u).choose a*(16*(3*a+u+1-a)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ d
        _ = _ := by rw [Nat.mul_assoc 11,←step];ring
    rw [pow_succ',pow_succ' 11]
    calc
      _ ≤ 16*(11^u*(3*a+u).choose a) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 16 (ih (by omega))
      _ = 11^u*(16*(3*a+u).choose a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ r
      _ = _ := by rw [show 3*a+(u+1) = 3*a+u+1 by omega];ring

theorem reference (a d u k : ℕ) (hk : a=k+1) (room : 5*u≤a) (hd : d≤a+u) :
    (3*a+u).choose a ≤ 4*(2^(a+u-d)*ways (2*a+d) k) := by
  have h := Nat.add_one_mul_choose_eq (3*a+u-1) k
  rw [show 3*a+u-1+1=3*a+u by omega,←hk] at h
  have first : (3*a+u).choose a ≤ 4*(3*a+u-1).choose k := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<a)
    rw [←h,show 4*(3*a+u-1).choose k*a=(4*a)*(3*a+u-1).choose k by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have bin : (3*a+u-1).choose k ≤ ways (3*a+u) k := by
    rw [standard_count]
    exact (Nat.choose_le_choose k (by omega : 3*a+u-1 ≤ 3*a+u)).trans
      (single_le_sum (f:=fun j => (3*a+u).choose j) (fun _ _ => Nat.zero_le _) (by simp))
  have b := doubling (2*a+d) k (a+u-d)
  rw [show 2*a+d+(a+u-d) = 3*a+u by omega] at b
  exact first.trans (Nat.mul_le_mul_left _ (bin.trans b))

theorem compare (a d u k : ℕ) (hk : a=k+1) (room : 5*u≤a) (hd : d≤a+u)
    (hit : Extra (2*a+d) k) :
    16^u*(3*a).choose a ≤ 16*a*11^u * 2^(a+u) * (2*a+u).choose (d/2) := by
  have base := rightward a u room
  have bound : ways (2*a+d) k ≤ 4*a*(2^d * (2*a+u).choose (d/2)) :=
    (count_bound a d k hk hit).trans (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))))
  calc
    _ ≤ _ := base
    _ ≤ _ := Nat.mul_le_mul_left _ (reference a d u k hk room hd)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound))
    _ = _ := by rw [show 2^(a+u) = 2^(a+u-d)*2^d by rw [←pow_add,Nat.sub_add_cancel hd]];ring

theorem tilt (a u t : ℕ) (h : 2*t≤a+u) :
    ((2*a+u).choose t)^2*27^a*3^u ≤ 256^a*16^u := by
  have one := single_le_sum (s:=range (2*a+u+1)) (a:=t)
    (f:=fun j => (1:ℕ)^j * 3^(2*a+u-j) * (2*a+u).choose j)
    (fun _ _ => Nat.zero_le _) (by rw [mem_range];omega)
  have eq := add_pow (1:ℕ) 3 (2*a+u)
  simp only [Nat.cast_id] at eq
  rw [one_pow,one_mul,←eq] at one
  have sq := Nat.pow_le_pow_left one 2
  rw [mul_pow,←pow_mul,←pow_mul] at sq
  calc
    _ = 3^(3*a+u) * ((2*a+u).choose t)^2 := by rw [pow_add,pow_mul];ring
    _ ≤ 3^((2*a+u-t)*2) * ((2*a+u).choose t)^2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ (1+3)^( (2*a+u)*2) := sq
    _ = _ := by rw [show (2*a+u)*2=4*a+2*u by omega,pow_add,pow_mul,pow_mul];rfl

theorem barred (a d u k : ℕ) (hk : a=k+1) (room : 5*u≤a) (hd : d≤a+u)
    (limit : quiet a u) : ¬Extra (2*a+d) k := by
  intro hit
  have comp := compare a d u k hk room hd hit
  have t := tilt a u (d/2) (by omega)
  apply Nat.not_le.mpr limit
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 64^u)
  calc
    _ = (16^u*(3*a).choose a)^2 * 27^a * 3^u := by
      rw [mul_pow,←pow_mul,Nat.mul_comm u 2,pow_mul,show (12:ℕ)^u=4^u*3^u by rw [←mul_pow];rfl]
      rw [show ((16:ℕ)^2)^u=4^u*64^u by rw [←mul_pow];rfl]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left comp 2))
    _ = 256*a^2 * 121^u * (4^a*4^u) * (((2*a+u).choose (d/2))^2*27^a*3^u) := by
      have x : (2^(a+u))^2 = (4:ℕ)^a*4^u := by
        rw [←pow_add,←pow_mul,Nat.mul_comm (a+u) 2,pow_mul];rfl
      have y : ((11:ℕ)^u)^2 = 121^u := by rw [←pow_mul,Nat.mul_comm u 2,pow_mul];rfl
      rw [mul_pow,mul_pow,mul_pow,x,y]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ t
    _ = _ := by
      rw [show (1024:ℕ)^a=4^a*256^a by rw [←mul_pow];rfl,
          show (64:ℕ)^u=4^u*16^u by rw [←mul_pow];rfl]
      ring

theorem seed : quiet 959 64 := by
  unfold quiet
  rw [←standard_choose,←show (along (3*959) 959).1=choose (3*959) 959 by rw [along_exact]]
  decide +kernel

theorem grows (a : ℕ) (h : 959 ≤ a) :
    101*(3*a).choose a ≤ 15*(3*(a+1)).choose (a+1) := by
  have s : 101*((2*a+1)*(2*a+2)) ≤ 15*(3*(3*a+1)*(3*a+2)) := by
    nlinarith [Nat.mul_le_mul_right a h]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2*a+1)*(2*a+2))
  calc
    _ = (101*((2*a+1)*(2*a+2))) * (3*a).choose a := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ s
    _ = _ := by rw [Nat.mul_assoc 15,←reference_step a];ring

theorem pays (a : ℕ) (h : 959≤a) :
    19*1024*15^2*(a+1)^2 ≤ 16*27*101^2*a^2 := by
  nlinarith [Nat.mul_le_mul_right a h]

end Beyond

namespace Beyond
open Window.K Window.Warning Window.Center
set_option maxHeartbeats 2500000

def credit (a u i : ℕ) :=
  19^i * (256*a^2*1024^a*121^u) < 16^i * (((3*a).choose a)^2*27^a*12^u)

theorem step {a u i : ℕ} (h : 959≤a) (prev : credit a u i) : credit (a+1) u (i+1) := by
  have sq := Nat.pow_le_pow_left (grows a h) 2
  unfold credit at *
  apply Nat.lt_of_mul_lt_mul_left (a:=15^2)
  calc
    _ = (19^i*(256*1024^a*121^u)) * (19*1024*15^2*(a+1)^2) := by
      rw [pow_succ 19,pow_succ 1024]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (pays a h)
    _ = (16*27*101^2) * (19^i*(256*a^2*1024^a*121^u)) := by ring
    _ < (16*27*101^2) * (16^i*(((3*a).choose a)^2*27^a*12^u)) :=
      Nat.mul_lt_mul_of_pos_left prev (by decide)
    _ = (16^(i+1)*27^(a+1)*12^u) * (101*(3*a).choose a)^2 := by
      rw [pow_succ 16,pow_succ 27];ring
    _ ≤ _ := Nat.mul_le_mul_left _ sq
    _ = _ := by ring

theorem earn {a u : ℕ} (h : 959≤a) (base : quiet a u) (i : ℕ) : credit (a+i) u i := by
  induction i with
  | zero => simpa [credit,quiet] using base
  | succ i ih => exact step (a:=a+i) (by omega) ih

theorem spend {a u : ℕ} (h : credit a u 14) : quiet a (u+1) := by
  have eq : 121*16^14 ≤ 12*19^14 := by decide +kernel
  unfold credit at h
  unfold quiet
  apply Nat.lt_of_mul_lt_mul_left (a:=16^14)
  calc
    _ = 121*16^14 * (256*a^2*1024^a*121^u) := by rw [pow_succ 121];ring
    _ ≤ _ := Nat.mul_le_mul_right _ eq
    _ = 12 * (19^14*(256*a^2*1024^a*121^u)) := by ring
    _ < 12 * (16^14*(((3*a).choose a)^2*27^a*12^u)) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = _ := by rw [pow_succ 12];ring

theorem glide (a i : ℕ) (h : 959+14*i≤a) : quiet a (64+i) := by
  induction i generalizing a with
  | zero =>
    have u := earn (by decide : 959≤959) seed (a-959)
    rw [Nat.add_sub_of_le (show 959≤a by omega)] at u
    apply Nat.lt_of_mul_lt_mul_left (a:=16^(a-959))
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 16≤19) _)) u
  | succ i ih =>
    have q := spend (earn (show 959≤a-14 by omega) (ih (a-14) (by omega)) 14)
    rw [Nat.sub_add_cancel (by omega : 14≤a)] at q
    exact q

def extra (k : ℕ) := max ((k+14)/18) ((k-202)/14)
def endRow (k : ℕ) := 3*k+13+extra k

theorem large {k n : ℕ} (h : 958≤k) (lo : 2*k+1<n) (hi : n≤endRow k) :
    ¬Extra n k := by
  let i := (k-958)/14
  have ready : quiet (k+1) (64+i) := glide _ _ (by unfold i;omega)
  have room : 5*(64+i) ≤ k+1 := by unfold i;omega
  have hd : n-2*(k+1) ≤ k+1+(64+i) := by unfold endRow extra at hi;unfold i;omega
  have e := barred (k+1) _ _ k rfl room hd ready
  rwa [Nat.add_sub_of_le (by omega : 2*(k+1) ≤ n)] at e
end Beyond
