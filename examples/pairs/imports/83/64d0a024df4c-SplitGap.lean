import LocalPacket

/- A passing split and a different offset are different pieces of information.
   The same low word can be read below many consecutive splits. -/
namespace Spacing
open Stripes.SquareTest Stripes.Expansion
variable {m q r t s z u b : ℕ}

def stride (m r s : ℕ) := 2^(m-s+2*r)
def off (m t s : ℕ) := t%2^(m-s)
def Test (m q r t s : ℕ) :=
  WindowAt m q t s ∧ q+2*r≤s ∧ 2^(2*r)∣t/2^(m-s)
def gap (r s z : ℕ) := s+2+2*r≤z ∧ 2^s+2*r<z+s
def Joint (m q r t s z : ℕ) :=
  t≤extent m q ∧ 2^r∣t ∧ s<z ∧ Test m q r t s ∧ Test m q r t z ∧ off m t s≠off m t z
def build (m r s z : ℕ) := stride m r s + stride m r z + 2^r
def Several (m q r : ℕ) := ∃ t s z, Joint m q r t s z
def capacity (p q r : ℕ) := q+4*r+2≤p ∧ 2^(q+2*r)<p+q

lemma in_line (h : Test m q r t s) : t % stride m r s=off m t s := by
  obtain ⟨w,eq⟩ := h.2.2
  have e := Nat.mod_add_div t (2^(m-s))
  rw [eq,←mul_assoc,←pow_add] at e
  have small : off m t s<stride m r s :=
    (Nat.mod_lt t (Nat.two_pow_pos (m-s))).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : m-s≤m-s+2*r))
  calc
    _ = (off m t s + stride m r s*w)%stride m r s := congrArg (·%stride m r s) e.symm
    _ = off m t s := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

lemma start_at (h : Test m q r t s) : stride m r m.log2<t := by
  have above := h.1.above
  have pos := h.1.pos
  have le := h.1.limit
  have pay := Nat.le_of_dvd (show 0<t/2^(m-s) from Nat.div_pos above.le (Nat.two_pow_pos _)) h.2.2
  have lower := Nat.mul_le_mul_left (2^(m-s)) pay
  have e := Nat.div_add_mod t (2^(m-s))
  have hi := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : m-m.log2+2*r≤m-s+2*r)
  unfold stride
  apply lt_of_le_of_lt hi
  rw [pow_add]
  omega

theorem longer (late : 28≤m) (lo : 2≤q) (hi : q≤m.log2)
    (fit : t≤extent m q) (bits : 2^r∣t) (bound : t≤stride m r m.log2) : Full m t := by
  by_contra no
  obtain ⟨s,h⟩ := digit_test late lo hi fit bits no
  exact bound.not_gt (start_at (m:=m) (q:=q) (r:=r) (s:=s) h)

theorem apart (late : 28≤m) (h : Joint m q r t s z) :
    q+2*r≤s ∧ gap r s z ∧ z≤m.log2 := by
  obtain ⟨_,_,lt,a,b,ne⟩ := h
  have lo := a.2.1
  have up := b.1.limit
  have room := (covers late).2
  have big : stride m r z≤off m t s := by
    by_contra! small
    have divides : stride m r z∣stride m r s := Nat.pow_dvd_pow _ (by omega)
    exact ne (calc
      _ = off m t s%stride m r z := (Nat.mod_eq_of_lt small).symm
      _ = t%stride m r z := by rw [←in_line a,Nat.mod_mod_of_dvd _ divides]
      _ = _ := in_line b)
  have half : 2^((m-z+2*r)+1)<2^(m-s) := by
    have e := a.1.left
    unfold stride off at big
    rw [pow_succ]
    omega
  have close := big.trans_lt a.1.edge
  have f := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp half
  have g := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp close
  unfold gap
  omega

lemma block (qs : q+2*r≤s) (hi : s≤m.log2) (eq : t=2^(m-s)*b+u)
    (pos : 0<b) (div : 2^(2*r)∣b) (live : 0<u) (low : 2*u<2^(m-s)) (short : u<margin m s) :
    Test m q r t s ∧ off m t s=u := by
  have above := Nat.mul_le_mul_left (2^(m-s)) (show 1≤b from pos)
  have v : t%2^(m-s)=u := by rw [eq,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : u<2^(m-s))]
  have w : t/2^(m-s)=b := by
    rw [eq,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
  exact ⟨⟨⟨by omega,hi,by omega,by rwa [v],by rwa [v],by rwa [v]⟩,qs,by rwa [w]⟩,v⟩

theorem attain (late : 28≤m) (lo : 2≤q) (a : q+2*r≤s)
    (g : gap r s z) (hi : z≤m.log2) : Joint m q r (build m r s z) s z := by
  obtain ⟨one,two⟩ := g
  have room := (covers late).2
  have e := Nat.two_pow_pos r
  have u : 2*2^r<2^(m-z) := by
    rw [←pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have last : 2^r<margin m z := by
    have lim := (Nat.pow_le_pow_right (by decide : 0<2) hi).trans
      (Nat.log2_self_le (by omega))
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have small : stride m r z*4 ≤ 2^(m-s) := by
    unfold stride
    rw [show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have next : stride m r z*2 ≤ margin m s := by
    unfold stride margin
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have limit : stride m r s ≤ 2^(m-q) := Nat.pow_le_pow_right (by decide) (by omega)
  have l : 2^(m-s) ≤ stride m r s := Nat.pow_le_pow_right (by decide) (by omega)
  have y : 2^(m-z) ≤ stride m r z := Nat.pow_le_pow_right (by decide) (by omega)
  let t := build m r s z
  have left : t=2^(m-s)*2^(2*r)+(stride m r z+2^r) := by
    unfold t build
    rw [← pow_add,add_assoc];rfl
  have right : t=2^(m-z)*(2^(2*r)*(2^(z-s)+1))+2^r := by
    unfold t build stride
    rw [←mul_assoc,←pow_add,mul_add,mul_one,←pow_add,
      show m-z+2*r+(z-s)=m-s+2*r by omega]
  obtain ⟨first,w1⟩ := block a (by omega : s≤m.log2) left (Nat.two_pow_pos _) (dvd_refl _)
    (by omega) (by omega) (by omega)
  obtain ⟨second,w2⟩ := block (by omega : q+2*r≤z) hi right (by positivity) (dvd_mul_right ..)
    e u last
  change Joint m q r t s z
  refine ⟨?_,?_,by omega,first,second,by omega⟩
  · unfold extent t build
    rw [pow_succ]
    omega
  · rw [right]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Nat.pow_dvd_pow _ (by omega)) _) _) (dvd_refl _)

theorem sharp (late : 28≤m) (lo : 2≤q) :
    (∃ t, Joint m q r t s z) ↔ q+2*r≤s ∧ gap r s z ∧ z≤m.log2 := by
  constructor
  · rintro ⟨_,h⟩;exact apart late h
  · rintro ⟨a,b,c⟩;exact ⟨_,attain late lo a b c⟩

lemma increases (le : s≤z) : 2^s+z≤2^z+s := by
  induction z,le using Nat.le_induction with
  | base => exact le_rfl
  | succ z _ ih =>
    have := Nat.two_pow_pos z
    rw [pow_succ]
    omega

theorem first_two (late : 28≤m) (lo : 2≤q) :
    Several m q r ↔ capacity m.log2 q r := by
  constructor
  · rintro ⟨t,s,z,h⟩
    obtain ⟨a,⟨b,c⟩,d⟩ := apart late h
    have := increases a
    unfold capacity
    omega
  · rintro ⟨a,b⟩
    exact ⟨_,q+2*r,m.log2,attain late lo le_rfl (by unfold gap;omega) le_rfl⟩

theorem first_even (late : 28≤m) : Several m 2 1 ↔ 2^15≤m := by
  rw [first_two late (by decide),← Nat.le_log2 (by omega : m≠0)]
  unfold capacity
  norm_num
  omega

end Spacing
