import RunClasses

noncomputable section
namespace Stripes.Run
open Center Frequency Seeds Window.Settling

variable {a n p k x e b d : ℕ}

def cylinder (a b d e x : ℕ) : Prop :=
  1 ≤ e ∧ x < 2^e ∧ x%2=b ∧
  ∀ k i, k%2=b → (Seed k a i ↔ i=d ∧ k%2^e=x)

theorem Shape.input_class (g : Shape a n p) (test : RowTest a)
    (one : Qualifies x a p) :
    cylinder a (x%2) (level x a p) (width x a p) (x%2^(width x a p)) := by
  have lo := (g.width_eq x).2
  have dv := dvd_pow_self 2 (by omega : width x a p ≠ 0)
  refine ⟨lo,Nat.mod_lt _ (Nat.two_pow_pos _),Nat.mod_mod_of_dvd _ dv,?_⟩
  intro k i parity
  rw [g.class_iff test one parity.symm,eq_comm (a:=x%2^width x a p)]

theorem Shape.paid_word (g : Shape a n p) (test : RowTest a) (parity : b < 2) :
    ∃ d e x y, cylinder a b d e x ∧ y < 2^(e+1) ∧ y%2^e=x ∧
      ∀ k, k%2^(e+1)=y → Stripes.loss (cleared k) a d=2 := by
  obtain ⟨z,rem,one,extra⟩ := g.obtained test parity
  have cls := g.input_class test one
  rw [rem] at cls
  let w := width z a p
  have less := Nat.mod_lt z (Nat.two_pow_pos w)
  have choose : ∃ y < 2^(w+1), y%2^w=z%2^w ∧ y≠z%2^(w+1) := by
    by_cases same : z%2^(w+1)=z%2^w
    · refine ⟨z%2^w+2^w,by rw [pow_succ];omega,?_,?_⟩
      · rw [Nat.add_mod_right,Nat.mod_mod]
      · have := Nat.two_pow_pos w
        omega
    · exact ⟨z%2^w,less.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),
        Nat.mod_mod _ _,Ne.symm same⟩
  obtain ⟨y,small,keep,ne⟩ := choose
  refine ⟨_,_,_,y,cls,small,keep,fun k hk => g.half_loss test one extra ?_ ?_⟩
  · rw [← keep,← hk,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ w))]
  · exact fun eq => ne (hk.symm.trans eq)

/-- Arbitrarily late local losses on each parity, at every sufficiently
    large address of this shape, with all higher input bits free. -/
theorem Shape.infinite (g : Shape a n p) (large : 65536 ≤ a) (parity : b < 2) :
    ∃ d e x y, cylinder a b d e x ∧ y < 2^(e+1) ∧ y%2^e=x ∧
      ∀ k, k%2^(e+1)=y → Stripes.loss (cleared k) a d=2 :=
  g.paid_word (g.row_test large) parity

end Stripes.Run
