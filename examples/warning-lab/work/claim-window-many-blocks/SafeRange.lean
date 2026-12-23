import OtherResidues
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u t r d g i x y : ℕ}

-- Working with d − 1 as the largest earlier index retains the endpoint.
structure Band (u t d g : ℕ) : Prop where
  pos : 0 < d
  fits : d≤2^(g+1)
  safe : 2*t+g<2*u-2

def depthAt (d i : ℕ) := (bill d i).trailingZeros
def window (g : ℕ) := 2^(g+1)
def tag (g x : ℕ) := x % window g

theorem Band.near (b : Band u t d g) (pi : 0 < i) (le : i≤d) :
    Near u t d g i (depthAt d i) := by
  have := b.safe
  exact ⟨pi,le,b.fits,true_depth (bill_pos pi le),by omega⟩

theorem tag_lt (g x : ℕ) : tag g x < 2^(g+1) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem tag_lane (g x : ℕ) : LaneAt g (tag g x) x :=
  ⟨Nat.mod_le _ _,(Nat.mod_mod _ _).symm⟩

theorem tag_odd (g : ℕ) (ox : Odd x) : Odd (tag g x) := by
  rw [Nat.odd_iff,tag,window,Nat.mod_mod_of_dvd _ (show 2 ∣ 2^(g+1) from
    Nat.pow_dvd_pow _ (by omega : 1≤g+1))]
  exact Nat.odd_iff.mp ox

theorem Regular.large (h : Regular u t r) (pd : 0 < d) :
    2^u < size u d r := by
  have := Nat.le_mul_of_pos_right (2^u) pd
  have := h.pos
  unfold size
  omega

theorem Regular.allowance_odd (h : Regular u t r) (d : ℕ) :
    Odd (size u d r) := by
  have := h.high
  have := h.pos
  exact ⟨width u*d+r-1,by unfold size;rw [←twice_width (by omega : 1≤u),mul_assoc];omega⟩

theorem Regular.time (h : Regular u t r) (pd : 0 < d) :
    3*u-2 < size u d r := by
  have v := h.high
  have q := u_room (by omega : 3≤u)
  have := h.large pd
  omega

-- Even the cheap two conditions suffice for the uniqueness claim.
def Possible (u d r x : ℕ) :=
  Odd x ∧ 2^u*x≤Nat.lcmUpto (size u d r)*2 ∧ 2^(2*size u d r)∣count u d r x

theorem possible_of_hit (h : Regular u t r) (pd : 0 < d) (ox : Odd x)
    (hit : Extra (row u x) (size u d r)) : Possible u d r x := by
  have high := h.high
  have a := h.time pd
  have v := uniform_bound (by omega) (h.allowance_odd d) hit
  rw [row_next _ ox.pos] at v
  exact ⟨ox,v,halfway_divides _ _ hit⟩

theorem Possible.inside (h : Regular u t r) (b : Band u t d g)
    (cand : Possible u d r x) : tag g x ≤ d := by
  by_contra! miss
  have short := other_value h b.pos miss (tag_lt g x).le cand.1 (tag_lane g x) b.safe
  have v := outside_bill b.pos miss (tag_lt g x).le
    (true_depth (Nat.choose_pos (by omega : d≤ (tag g x - 1))))
  have a := h.time b.pos
  have l := b.safe
  exact short.2 (dvd_trans (Nat.pow_dvd_pow _ (by omega)) cand.2.2)

theorem Possible.short (h : Regular u t r) (pd : 0 < d) (c : Possible u d r x) :
    2^(u+2*t)*x<2^(2*size u d r) := by
  have hi := h.high
  rw [pow_add,mul_right_comm,mul_comm _ (2^(2*t)),pow_mul (2:ℕ) 2 (size u d r)]
  exact (Nat.mul_le_mul_left _ c.2.1).trans_lt
    (room_bound (e:=2*t) (by omega) (h.large pd) (by omega))

theorem Possible.small (h : Regular u t r) (pd : 0 < d) (c : Possible u d r x)
    (v : ℕ) : x < 2^(2*size u d r+v-(u+2*t)) := by
  have high := h.high
  have above := h.time pd
  have z := (c.short h pd).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right _ v))
  rw [←Nat.add_sub_of_le (by omega : u+2*t≤2*size u d r+v),pow_add (2:ℕ) (u+2*t)] at z
  exact Nat.lt_of_mul_lt_mul_left z

theorem same_tag (h : Regular u t r) (b : Band u t d g)
    (a : Possible u d r x) (c : Possible u d r y) (same : tag g x=tag g y) : x=y := by
  let i := tag g x
  let v := depthAt d i
  have p : 0 < i := (tag_odd g a.1).pos
  have Y : LaneAt g i y := by unfold i; rw [same];exact tag_lane g y
  have time := h.time b.pos
  have high := h.high
  have pay : 2*size u d r+v=u+2*t+(2*size u d r+v-(u+2*t)) := by omega
  have eq := resolution h (b.near p (a.inside h b)) a.1 c.1 (tag_lane g x) Y pay
  have mod := eq.mp ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right a.2.2 y)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right c.2.2 x)).symm)
  exact mod.eq_of_lt_of_lt (a.small h b.pos v) (c.small h b.pos v)

end Window.Many
