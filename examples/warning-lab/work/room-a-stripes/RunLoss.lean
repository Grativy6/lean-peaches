import RightLift

noncomputable section
namespace Stripes.Run
open Center Density Frequency Flow Seeds Window.Settling
open scoped Classical

variable {a n p b k d x : ℕ}

theorem Shape.quarter (g : Shape a n p) (test : RowTest a) (one : Qualifies x a p)
    (even : cost x a+p+1=2*level x a p) :
    ∃ y < 2^(width x a p+2), y%2^(width x a p)=x%2^(width x a p) ∧
      ∀ k, k%2^(width x a p)=x%2^(width x a p) →
        (¬Pays k a (level x a p) ↔ k%2^(width x a p+2)=y) := by
  obtain ⟨y,bound,rem,high⟩ := g.right_lift test one (by omega) 2
  obtain ⟨bill,two⟩ := g.accept test one rem.symm
  have w := g.compare test one two (parity_of_mod (g.width_eq x).2 rem.symm)
  refine ⟨y,bound,rem,fun k hk => ?_⟩
  have same : y%2^(width y a p)=k%2^(width y a p) := by rw [← w,rem,hk]
  have pairing := g.right_reflect test two same 2
  rw [← w,show level y a p=level x a p by rw [level,level,bill],← bill,
    Nat.mod_eq_of_lt bound] at pairing
  have hit := (g.class_iff test one
    (parity_of_mod (g.width_eq x).2 hk.symm)).mpr ⟨rfl,hk.symm⟩
  rw [(g.value_cost hit).2,not_not,eq_comm (a:=k%2^_),← pairing]
  rw [show 2*(level x a p:ℤ)-p-1+2=(cost x a:ℤ)+(2:ℕ) by omega]
  exact ⟨fun h => h.sub high,fun h => by simpa using h.add high⟩

/-- The 3/4 alternative is a single exceptional extension by two
    further bits. The indicated input congruence already fixes parity. -/
def Pattern (a b d e z : ℕ) : Prop :=
  cylinder a b d e z ∧
  (∀ k i, k%2=b → a < 2^i → (i≠d ∨ k%2^e≠z) →
     Stripes.loss (cleared k) a i=0) ∧
  ((e=d-1 ∧ ∀ k, k%2^e=z → Stripes.loss (cleared k) a d=2) ∨
   (e=d-2 ∧ ∃ y < 2^(e+2), y%2^e=z ∧
      ∀ k, k%2^e=z →
        (Stripes.loss (cleared k) a d=if k%2^(e+2)=y then 0 else 2) ∧
        (symbol k (a+2^d) (d+1)=if k%2^(e+2)=y then 3 else 1)))

theorem Shape.pattern (g : Shape a n p) (test : RowTest a) (one : Qualifies x a p) :
    Pattern a (x%2) (level x a p) (width x a p) (x%2^(width x a p)) := by
  refine ⟨g.input_class test one,?_,?_⟩
  · intro k i same lo no
    have old : 4 ≤ i := by have := g.depth_bound lo;have := g.gap;have := g.length;omega
    have none : ¬Seed k a i := by
      intro hit
      obtain ⟨t,v⟩ := (g.class_iff test one same.symm).mp hit
      exact no.elim (fun h => h t) (fun h => h v.symm)
    exact (last_two le_rfl lo old (g.cap lo k) none).2.2
  have old : 4 ≤ level x a p := by have := g.mature x;have := g.gap;have := g.length;omega
  by_cases even : cost x a+p+1=2*level x a p
  · obtain ⟨y,small,rem,rule⟩ := g.quarter test one even
    refine Or.inr ⟨by unfold width;omega,y,small,rem,?_⟩
    intro k hk
    have hit := (g.class_iff test one
      (parity_of_mod (g.width_eq x).2 hk.symm)).mpr ⟨rfl,hk.symm⟩
    have yes := rule k hk
    obtain ⟨paid,which⟩ := fork old hit
    rcases which with ⟨p,l⟩|⟨no,r,l⟩
    · have ne := mt yes.mpr (not_not.mpr p)
      rw [ite_eq_right ne,ite_eq_right ne]
      exact ⟨l,paid.mp p⟩
    · rw [ite_eq_left (yes.mp no),ite_eq_left (yes.mp no)]
      exact ⟨l,r⟩
  have odd : cost x a+p+1=2*level x a p+1 := by unfold level at *;omega
  refine Or.inl ⟨by unfold width;omega,?_⟩
  intro k hk
  obtain ⟨bill,le,high⟩ := g.accept test one hk.symm
  rw [show level x a p=level k a p by rw [level,level,bill]]
  exact g.direct le high (Or.inl ⟨level x a p,by rw [← bill,odd]⟩)

theorem Shape.rule (g : Shape a n p) (test : RowTest a) (parity : b < 2) :
    ∃ d e z, n < d ∧ Pattern a b d e z := by
  obtain ⟨x,rem,one,_⟩ := g.obtained test parity
  rw [← rem]
  exact ⟨_,_,_,g.mature x,g.pattern test one⟩

/-- An infinite family with any number of leading one-bits.
    The small rows can alternatively use Shape.rule and a RowTest. -/
theorem Shape.large_rule (g : Shape a n p) (large : 65536 ≤ a) (parity : b < 2) :
    ∃ d e z, n < d ∧ Pattern a b d e z :=
  g.rule (g.row_test large) parity

end Stripes.Run
