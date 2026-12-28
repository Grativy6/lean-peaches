import Diamond

namespace Roster

-- A vertical band has two phases. The quotient can be reduced to its parity.
def band (L t x y : Nat) :=
  (2*(L-t))*(y%t)+(x+(L-t)*(y/t))%(2*(L-t))

variable {m x u y v p q a b L t : Nat}

theorem noWrap (lt : x<u) (short : u<x+m) : x%m≠u%m := by
  intro same
  have ax := Nat.mod_add_div x m
  have au := Nat.mod_add_div u m
  have h : x/m<u/m := Nat.lt_of_mul_lt_mul_left (show m*(x/m)<m*(u/m) by omega)
  have z := Nat.mul_le_mul_left m h
  rw [Nat.mul_succ] at z
  omega

theorem closeMod (close : gap x u<m) (same : x%m=u%m) : x=u := by
  unfold gap at close
  rcases Nat.lt_trichotomy x u with h|h|h
  · exact (noWrap h (by omega) same).elim
  · exact h
  · exact (noWrap h (by omega) same.symm).elim

theorem uniqueSlot (same : m*p+a=m*q+b) (l : a<m) (r : b<m) : p=q ∧ a=b := by
  have le (i j : Nat) (cap : m*i<m*j+m) : i≤j := by
    rw [←Nat.mul_succ] at cap
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left cap)
  have eq : p=q := Nat.le_antisymm (le p q (by omega)) (le q p (by omega))
  subst q;exact ⟨rfl,by omega⟩

theorem phase (x b q : Nat) :
    (x+b*q)%(2*b)=(x+b*(q%2))%(2*b) := by
  have e : x+b*q=x+b*(q%2)+(2*b)*(q/2) := by
    have p := congrArg (fun a => b*a) (Nat.mod_add_div q 2)
    rw [Nat.mul_add] at p
    have : b*(2*(q/2))=(2*b)*(q/2) := by grind
    omega
  rw [e,Nat.add_mul_mod_self_left]

theorem evenSize (L t : Nat) : marks L (2*t)=2*(L-t)*t := by
  have e : (2*t)*(2*t)=2*(2*t*t) := by grind
  rw [marks,e,Nat.mul_div_cancel_left _ (by decide),Nat.mul_sub,Nat.sub_mul,
    Nat.mul_assoc 2 t L,Nat.mul_assoc 2 L t,Nat.mul_comm t L]

theorem bandFits (pos : 0<t) (cap : 2*t≤L) (x y : Nat) :
    band L t x y<marks L (2*t) := by
  rw [evenSize,band]
  have p := Nat.mod_lt (x+(L-t)*(y/t)) (show 0<2*(L-t) by omega)
  have q := Nat.mul_le_mul_left (2*(L-t)) (Nat.mod_lt y pos)
  rw [Nat.mul_succ] at q;omega

theorem rowPair (same : y%t=v%t) (short : gap y v<2*t) (le : y≤v) :
    y=v ∨ v=y+t := by
  unfold gap at short
  have a := Nat.mod_add_div y t
  have b := Nat.mod_add_div v t
  have upper : v/t<y/t+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    rw [Nat.mul_add,Nat.mul_two];omega
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · exact .inl eq
  have low : y/t<v/t := Nat.lt_of_mul_lt_mul_left (show t*(y/t)<t*(v/t) by omega)
  have eq := congrArg (fun z => t*z) (show v/t=y/t+1 by omega)
  rw [Nat.mul_succ] at eq
  right;omega

theorem bandSafe (pos : 0<t) (cap : 2*t≤L) (le : y≤v)
    (short : gap y v<2*t) (nearby : gap x u+gap y v<L)
    (same : band L t x y=band L t u v) : x=u ∧ y=v := by
  have m : 0<2*(L-t) := by omega
  obtain ⟨equal,inside⟩ := uniqueSlot same (Nat.mod_lt _ m) (Nat.mod_lt _ m)
  rcases rowPair equal short le with h|h
  · subst v;have := closeMod (by unfold gap at *;omega) inside
    exact ⟨by omega,rfl⟩
  · subst v;rw [Nat.add_div_right y pos,Nat.mul_succ] at inside
    unfold gap at nearby
    exact (noWrap (by omega) (by omega) inside).elim
end Roster
