import RightMotion

noncomputable section
namespace Stripes.Run
open Center Frequency Seeds Moments

variable {a n p b k q x : ℕ}

theorem Shape.right_compare (g : Shape a n p) (test : RowTest a)
    (one : Qualifies b a p) (same : b%2^(width b a p)=k%2^(width b a p))
    (le : b ≤ k) (q : ℕ) :
    High (rightValue k a (level b a p)-rightValue b a (level b a p)) ((cost b a:ℤ)+q) ↔
    b%2^(width b a p+q)=k%2^(width b a p+q) := by
  rcases le.eq_or_lt with eq|lt
  · subst k
    simp [High]
  obtain ⟨u,ord⟩ := OrderTwo.exists_of_ne (show ((k-b:ℕ):ℤ) ≠ 0 by omega)
  have div := (Nat.modEq_iff_dvd' le).mp
    (show b ≡ k [MOD 2^(width b a p)] from same)
  have lower : width b a p ≤ u := ord.le (by exact_mod_cast div)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le lower
  have jump := g.motion test one ord
  rw [Nat.sub_add_cancel le] at jump
  change _ ↔ b ≡ k [MOD 2^(width b a p+q)]
  rw [Nat.modEq_iff_dvd' le]
  constructor
  · intro hit
    have := jump.le hit
    exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) (show width b a p+q ≤ width b a p+s by omega)) ord.lower
  · intro dv
    have := ord.le (show (2:ℤ)^(width b a p+q) ∣ ((k-b:ℕ):ℤ) by exact_mod_cast dv)
    exact jump.high.of_le (by omega)

theorem Shape.right_reflect (g : Shape a n p) (test : RowTest a)
    (one : Qualifies b a p) (same : b%2^(width b a p)=k%2^(width b a p)) (q : ℕ) :
    High (rightValue k a (level b a p)-rightValue b a (level b a p)) ((cost b a:ℤ)+q) ↔
    b%2^(width b a p+q)=k%2^(width b a p+q) := by
  rcases le_total b k with le|le
  · exact g.right_compare test one same le q
  obtain ⟨bill,two⟩ := g.accept test one same
  have w : width k a p=width b a p := by rw [width,width,level,level,bill]
  have eq := g.right_compare test two (by rw [w]; exact same.symm) le q
  rw [w,show level k a p=level b a p by rw [level,level,bill],← bill] at eq
  rw [eq_comm (a:=b%2^_),← eq]
  exact ⟨fun h => by simpa using h.neg,fun h => by simpa using h.neg⟩

theorem Shape.right_lift (g : Shape a n p) (test : RowTest a) (one : Qualifies x a p)
    (even : cost x a=2*level x a p-p-1) (q : ℕ) :
    ∃ k < 2^(width x a p+q), k%2^(width x a p)=x%2^(width x a p) ∧
      High (rightValue k a (level x a p)) ((cost x a:ℤ)+q) := by
  induction q with
  | zero =>
    let k := x%2^(width x a p)
    have rem : x%2^(width x a p)=k%2^(width x a p) := (Nat.mod_mod _ _).symm
    have hit := (g.class_iff test one (parity_of_mod (g.width_eq x).2 rem)).mpr ⟨rfl,rem⟩
    have c := (g.value_cost hit).1
    have large := g.mature x
    have len := g.length
    exact ⟨k,Nat.mod_lt _ (Nat.two_pow_pos _),rem.symm,c.of_le (by omega)⟩
  | succ q ih =>
    obtain ⟨k,small,rem,hit⟩ := ih
    have pass : x%2=k%2 := parity_of_mod (g.width_eq x).2 rem.symm
    obtain ⟨bill,two⟩ := g.accept test one rem.symm
    have eq := g.compare test one two pass
    have step := g.motion test two (q:=q) (N:=2^(width x a p+q)) (by
      rw [← eq,Nat.cast_pow,Nat.cast_ofNat];exact OrderTwo.pow _)
    rw [show level k a p=level x a p by rw [level,level,bill],← bill] at step
    rw [← Nat.add_assoc,pow_succ,Nat.cast_succ,← add_assoc]
    by_cases done : High (rightValue k a (level x a p)) ((cost x a:ℤ)+q+1)
    · exact ⟨k,by omega,rem,done⟩
    have extra := cancel_equal step (visible hit done)
    rw [sub_add_cancel] at extra
    have dv : 2^(width x a p) ∣ 2^(width x a p+q) := pow_dvd_pow _ (Nat.le_add_right _ _)
    refine ⟨2^(width x a p+q)+k,by omega,?_,extra⟩
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,zero_add,Nat.mod_mod,rem]

end Stripes.Run
