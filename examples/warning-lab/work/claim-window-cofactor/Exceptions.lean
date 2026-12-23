import CheckBoth
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

theorem captured (ha : a=2 ∨ a=3) (s : Pair n 16 a p e c d)
    (hp : p.Prime) (hi : 16<p) (lo : 16<n) (late : n≠33) (eq : ways n 16=2^(a*p^e)) :
    (c=a ∧ d=a+1) ∨ p∈extra a := by
  have up : 0<2^a-1 ∧ 2^a-1<p := by rcases ha with rfl|rfl <;> omega
  have safe : ¬p∣2^a-1 := fun v => up.2.not_ge (Nat.le_of_dvd up.1 v)
  have left : c∣720720*(2^a-1) := by rw [←constants.1];exact s.low.divides
  have right : d∣1680*(2^a-1) := by rw [←constants.2];exact s.divides
  have xh := (Nat.mod_modEq n 16).symm
  have yh := (Nat.mod_modEq n 6435).symm
  have cf := factors hp hi safe s.low.left xh yh
  have df := factors hp hi safe s.high (xh.add_right 1) (yh.add_right 1)
  have hc := belongs ha left cf
  have hd := belongs ha (right.trans (Nat.mul_dvd_mul (by decide : 1680∣720720)
    (dvd_refl _))) df
  have l := permits lo late eq
  rw [even_kind hp hi] at l
  have check := (both (covered (Nat.mod_lt n (by decide : 0<6435))) l).1
  have aa : a%2+2=a := by omega
  rw [aa] at check
  have z := List.all_eq_true.mp (List.all_eq_true.mp check _ hc) _ hd
  rw [permit,ite_eq_left ⟨left,right,s.coprime,cf,df⟩,decide_eq_true_eq] at z
  rcases z with v|v
  · exact Or.inl v
  right
  have small : n ≡ d-1 [MOD p] := by
    have pos := Nat.pos_of_dvd_of_pos s.right (Nat.succ_pos n)
    have f := Nat.ModEq.sub (show 1≤n+1 by omega) pos (s.offset hp safe) (Nat.ModEq.refl 1)
    simpa using f
  have read := (row_digit hp small hi).symm
  rw [eq] at read
  have dv : p ∣ problemGap a c d := by
    rw [problemGap,along_exact]
    exact Nat.dvd_gcd (Window.Signs.dist_dvd (s.credit hp safe))
      (Window.Signs.dist_dvd (read.trans (remainder hp _ _)))
  have found := (Window.Signs.not_small hp hi).dvd_of_dvd_mul_left (dv.trans v)
  obtain ⟨r,mem,pr⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp found
  have prime : ∀ q∈extra a, Nat.Prime q := by
    rcases ha with rfl|rfl <;> unfold extra <;> norm_num
  rwa [((Nat.dvd_prime (prime r mem)).mp pr).resolve_left hp.ne_one]

theorem small_list (ha : 0<a) (le : a≤16) : a∈onList (a%2) := by
  have h : ∀ i : Fin 17, 0 < i.val → i.val∈onList (i.val%2) := by decide +kernel
  exact h ⟨a,by omega⟩ ha

theorem to_120 (ha : 0<a) (le : a≤16) (g : Allowed a (n%16) (n%6435)) :
    n ≡ a [MOD 120] ∧ ((a%2=1 ∨ a%8=0) → n%16=a%16) ∧
    n ≡ a [MOD oddMod a] ∧ (a=2 → n%6435=2) ∧ (a=3 → n%6435=3 ∨ n%6435=6033) := by
  have chk := both (covered (Nat.mod_lt n (by decide : 0<6435))) g.1
  obtain ⟨h8,h15,c,h,f⟩ := chk.2 a (small_list ha le) g.2
  rw [Nat.mod_mod_of_dvd _ (by decide : 8∣16)] at h8
  rw [Nat.mod_mod_of_dvd _ (by decide : 15∣6435)] at h15
  have z : oddMod a∣6435 := by unfold oddMod;split_ifs <;> decide
  rw [Nat.mod_mod_of_dvd _ z] at h
  exact ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 15)).mp
    ⟨h8,h15⟩,c,h,f⟩

end Window.Cofactor
