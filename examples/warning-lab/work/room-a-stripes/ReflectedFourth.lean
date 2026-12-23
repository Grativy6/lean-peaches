import JoinedWords

noncomputable section
namespace Stripes.Reflection
open Run Frequency Density Window.Settling
open scoped Classical

variable {a n p k l d e u v b x y : ℕ}

structure Fourth (a d e u x : ℕ) : Prop where
  bound : x < 2^d
  low : x%2^e=u
  test : ∀ k, k%2^e=u →
    (loss (cleared k) a d=if k%2^d=x then 0 else 2) ∧
    (symbol k (a+2^d) (d+1)=if k%2^d=x then 3 else 1)

theorem fourth (pattern : Pattern a b d e u) (old : 4 ≤ d) (step : e=d-2) :
    ∃ x, Fourth a d e u x := by
  have eq : e+2=d := by omega
  obtain ⟨_,x,low,rem,run⟩ := pattern.2.2.resolve_left (by rintro ⟨h,_⟩;omega)
  rw [eq] at low run
  exact ⟨x,low,rem,run⟩

theorem Fourth.high (h : Fourth a d e u x) : symbol x (a+2^d) (d+1)=3 := by
  rw [(h.test x h.low).2,ite_eq_left (Nat.mod_eq_of_lt h.bound)]

theorem Fourth.recognize (h : Fourth a d e u x) (rem : k%2^e=u)
    (triple : symbol k (a+2^d) (d+1)=3) : k%2^d=x := by
  rw [(h.test k rem).2] at triple
  split at triple <;> omega

theorem Fourth.matched (g : Shape a n p) (row : Joined a n d e u v)
    (first : Fourth a d e u x) (second : Fourth a d e v y) : Paired a d x y := by
  obtain ⟨k,_,partner⟩ := representatives a x d
  have le : e ≤ d := by have := row.width;omega
  have low := partner.words le
  rw [first.low] at low
  have rem := row.paired.partner low
  rw [Nat.mod_mod,Nat.mod_eq_of_lt row.right.1.2.1] at rem
  have high := (reflect g row.lo partner).2.2.mp first.high
  have top := second.recognize rem.symm high
  have result := partner.words le_rfl
  rwa [Nat.mod_eq_of_lt first.bound,top] at result

theorem Joined.exception (row : Joined a n d e u v) (g : Shape a n p)
    (step : e=d-2) :
    ∃ x y, Fourth a d e u x ∧ Fourth a d e v y ∧ Paired a d x y ∧
      ∀ k, symbol k (a+2^d) (d+1)=3 ↔ k%2^d=x ∨ k%2^d=y := by
  obtain ⟨x,X⟩ := fourth row.left row.start step
  obtain ⟨y,Y⟩ := fourth row.right row.start step
  have cheap : 2^e ∣ 2^d := pow_dvd_pow _ (by omega)
  refine ⟨x,y,X,Y,X.matched g row Y,?_⟩
  intro k
  constructor
  · intro high
    have entry := ((row.entry k d).mp ((right_three g row.lo).mp high).1).2
    exact entry.imp (fun h => X.recognize h high) (fun h => Y.recognize h high)
  · rintro (l|r)
    · have low : k%2^e=u := by rw [← Nat.mod_mod_of_dvd k cheap,l,X.low]
      rw [(X.test k low).2,ite_eq_left l]
    · have low : k%2^e=v := by rw [← Nat.mod_mod_of_dvd k cheap,r,Y.low]
      rw [(Y.test k low).2,ite_eq_left r]

theorem Joined.same_parities (row : Joined a n d e u v) (g : Shape a n p) :
    (e=d-1 ∧ ∀ k, (k%2^e=u ∨ k%2^e=v) → loss (cleared k) a d=2) ∨
    (e=d-2 ∧ ∃ x y, Fourth a d e u x ∧ Fourth a d e v y ∧ Paired a d x y) := by
  rcases row.width with h|h
  · have old := row.start
    have l := row.left.2.2.resolve_right (by rintro ⟨v,_⟩;omega)
    have r := row.right.2.2.resolve_right (by rintro ⟨v,_⟩;omega)
    exact Or.inl ⟨h,fun k choice => choice.elim (l.2 k) (r.2 k)⟩
  obtain ⟨x,y,l,r,pair,_⟩ := row.exception g h
  exact Or.inr ⟨h,x,y,l,r,pair⟩

end Stripes.Reflection
