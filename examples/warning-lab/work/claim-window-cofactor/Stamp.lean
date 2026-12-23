import OtherEight
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

open Window.Signs

theorem clean (hp : p.Prime) (hi : 16<p)
    (safe : ¬p∣2^a-1) (dv : x∣part a p e) : x.Coprime (16*6435) := by
  have unit (i : ℕ) (h : i≤16) (l : 0 < i) :=
    free_of hp safe dv l (by omega : i≤p)
  rw [show 16*6435=16*(9*5*11*13) by decide]
  exact (unit _ (by decide) (by decide)).mul_right
    ((((unit _ (by decide) (by decide)).mul_right (unit _ (by decide) (by decide))).mul_right
       (unit _ (by decide) (by decide))).mul_right (unit _ (by decide) (by decide)))

theorem factors (hp : p.Prime) (hi : 16<p)
    (safe : ¬p∣2^a-1) (f : ∃ x, x∣part a p e ∧ c*x=n)
    (s : n ≡ u [MOD 16]) (t : n ≡ r [MOD 6435]) :
    c.gcd (16*6435)=fixedPart u r := by
  obtain ⟨x,dv,rfl⟩ := f
  rw [← (clean hp hi safe dv).gcd_mul_right_cancel c,
     (show Nat.Coprime 16 6435 by decide).gcd_mul,s.gcd_eq,t.gcd_eq]
  rfl

def stamp (s r a : ℕ) : Prop := a.gcd (16*6435) = fixedPart s r ∧
    (a+1).gcd (16*6435)=fixedPart (s+1) (r+1)

instance (s r a : ℕ) : Decidable (stamp s r a) := by unfold stamp;infer_instance

theorem coded (hp : p.Prime) (hi : 16<p) (safe : ¬p∣2^a-1)
    (s : Pair n k a p e c (c+1)) : stamp (n%16) (n%6435) c := by
  have w := (Nat.mod_modEq n 16).symm
  have v := (Nat.mod_modEq n 6435).symm
  exact ⟨factors hp hi safe s.low.left w v, factors hp hi safe s.high
    (w.add_right 1) (v.add_right 1)⟩

theorem even_kind (hp : p.Prime) (hi : 16<p) (a e : ℕ) :
    a*p^e%2=a%2 := by
  have odd := (Stem.odd (p:=p) (b:=p^e) ⟨hp,e,rfl⟩ (by omega))
  rw [Nat.mul_mod,odd,mul_one,Nat.mod_mod]

def Allowed (a s r : ℕ) : Prop := s∈stages (a%2) r ∧ stamp s r a

theorem learn (hp : p.Prime) (hi : 16<p) (lo : 16<n) (late : n≠33)
    (safe : ¬p∣2^a-1) (s : Pair n 16 a p e a (a+1)) (eq : ways n 16=2^(a*p^e)) :
    Allowed a (n%16) (n%6435) := by
  have yes := permits lo late eq
  rw [even_kind hp hi] at yes
  exact ⟨yes,coded hp hi safe s⟩

def liftOptions (a : ℕ) : List ℕ := if a=2 then [1,3,7,21] else [1,7,49]
def possible (a s r : ℕ) := (liftOptions a).map fun u => fixedPart s r * u

theorem few (ha : a=2 ∨ a=3) (dv : u∣7*(2^a-1)) : u∈liftOptions a := by
  rcases ha with rfl|rfl
  · have list : ∀ z : Fin 22, z.val∣21 → z.val∈liftOptions 2 := by decide +kernel
    exact list ⟨u,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dv)⟩ dv
  have list : ∀ z : Fin 50, z.val∣49 → z.val∈liftOptions 3 := by decide +kernel
  exact list ⟨u,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dv)⟩ dv

theorem belongs (ha : a=2 ∨ a=3) (m : c∣720720*(2^a-1))
    (f : c.gcd (16*6435)=fixedPart u r) : c∈possible a u r := by
  have hc : 0<c := Nat.pos_of_dvd_of_pos m (Nat.mul_pos (by decide) (rest_pos (by omega)))
  have div : c∣16*6435*(7*(2^a-1)) := by rw [←mul_assoc];exact m
  have z := few ha (quotient_dvd hc div)
  have e := Nat.mul_div_cancel' (Nat.gcd_dvd_left c (16*6435))
  rw [f] at z e
  exact List.mem_map.mpr ⟨_,z,e⟩

end Window.Cofactor
