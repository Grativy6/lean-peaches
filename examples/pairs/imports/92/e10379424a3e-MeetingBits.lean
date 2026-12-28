import SingleWay
import NeighbourBits

namespace Fold
open Stripes Stripes.Lifted Stripes.Reflection Stripes.Run
variable {i j x y A n a b d p r : Nat}

def family (a : Nat) := a=138 ∨ a=394 ∨ a=650
def code (a r x : Nat) := family a ∧ x%2^19=start a r
def last (a b : Nat) :=
  if a=138 ∧ b=394 then 10 else
  if (a=394 ∧ b≠394) ∨ (a≠394 ∧ b=394) then 9 else 7
def compatible (A d x y : Nat) := A<2^d ∧ (∃ n p, Shape A n p) ∧ Paired A d x y

theorem limits (a b : Nat) : 7≤last a b ∧ last a b≤10 := by
  unfold last
  split_ifs <;> omega

theorem residue (c : code a 0 x) (g : code b 1 y) :
    Paired 10 (last a b) x y ∧ ¬Paired 10 (last a b+1) x y := by
  have eq (t : Nat) (p : t≤19) :
      Paired 10 t x y ↔ Paired 10 t (start a 0) (start b 1) := by
    unfold Paired Nat.ModEq
    rw [←Nat.mod_mod_of_dvd (x+y) (Nat.pow_dvd_pow 2 p), Nat.add_mod x y,
      c.2,g.2, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 p)]
  have hi := (limits a b).2
  rw [eq _ (by omega),eq (last a b+1) (by omega)]
  unfold Paired Nat.ModEq
  rcases c.1 with rfl|rfl|rfl <;> rcases g.1 with rfl|rfl|rfl <;> decide +kernel

theorem length_iff (c : code a 0 x) (g : code b 1 y) :
    Paired 10 d x y ↔ d≤last a b := by
  obtain ⟨yes,no⟩ := residue c g
  exact ⟨fun test => le_of_not_gt fun high => no (test.reduce high),yes.reduce⟩

theorem fixed (s : Shape A n p) (lo : A<2^d) (u : Paired A d x y)
    (t : Paired 10 7 x y) : A=10 := by
  have sm := s.gap
  have lt := s.length
  have deg := s.depth_bound lo
  have hi := s.form
  have pos := s.size.2.2
  have eq : (A-1)%16=9 := by
    have ea : (x+y)%16=(A-1)%16 := u.reduce (by omega : 4≤d)
    have eb : (x+y)%16=9 := t.reduce (by decide : 4≤7)
    exact ea.symm.trans eb
  have pp : p=3 := by
    by_contra hh
    have m : 16∣2^p := Nat.pow_dvd_pow 2 (by omega : 4≤p)
    have o : 16∣2^n := Nat.pow_dvd_pow 2 (by omega : 4≤n)
    omega
  subst p
  have nn : n=4 := by
    by_contra hh
    have m : 32∣2^n := Nat.pow_dvd_pow 2 (by omega : 5≤n)
    have ea : (x+y)%32=(A-1)%32 := u.reduce (by omega : 5≤d)
    have eb : (x+y)%32=9 := t.reduce (by decide : 5≤7)
    omega
  subst n
  omega

theorem window (c : code a 0 x) (g : code b 1 y) :
    compatible A d x y ↔ A=10 ∧ 4≤d ∧ d≤last a b := by
  constructor
  · rintro ⟨inside,⟨n,p,s⟩,pair⟩
    have e := fixed s inside pair ((residue c g).1.reduce (limits a b).1)
    subst A
    have h := s.depth_bound inside
    exact ⟨rfl,by have := s.length;have := s.gap;omega,(length_iff c g).mp pair⟩
  · rintro ⟨rfl,k,v⟩
    exact ⟨lt_of_lt_of_le (by decide : 10<2^4) (Nat.pow_le_pow_right (by decide) k),
      ⟨4,3,by constructor <;> decide⟩,(length_iff c g).mpr v⟩

theorem actual {C D W C' D' W' B m : Nat} (s : Prefix A a n) (u : Prefix B b m)
    (ev : Row A (start a 0) (rate a 0) x C D W)
    (od : Row B (start b 1) (rate b 1) y C' D' W') :
    compatible i d x y ↔ i=10 ∧ 4≤d ∧ d≤last a b :=
  window ⟨s.base,ev.same⟩ ⟨u.base,od.same⟩

theorem uniquely_ten (c : code a 0 x) (g : code b 1 y) :
    compatible A 10 x y ↔ A=10 ∧ a=138 ∧ b=394 := by
  rw [window c g]
  unfold last
  split_ifs <;> omega

end Fold
