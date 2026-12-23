import ReflectedValue

noncomputable section
namespace Stripes.Reflection
open Run Seeds Frequency Density Window.Settling

variable {a n p k l d e : ℕ}

theorem same_place (g : Shape a n p) (hit : Seed k a d)
    (same : k%2^d=l%2^d) :
    Seed l a d ∧ Run.cost l a=Run.cost k a ∧ loss (cleared l) a d=loss (cleared k) a d := by
  obtain ⟨le,eq,high⟩ := (g.criterion hit.1).mp hit
  have one : Qualifies k a p := ⟨le,high⟩
  have small := (room g hit).2.1
  have narrow := (Nat.ModEq.of_dvd (pow_dvd_pow 2 small.le)
    (show k ≡ l [MOD 2^d] from same))
  have sameLow : k%2^(Run.width k a p)=l%2^(Run.width k a p) := narrow
  obtain ⟨price,two⟩ := g.accept g.all_rows one sameLow
  refine ⟨(g.criterion hit.1).mpr ⟨two.1,by rw [eq,Run.level,Run.level,price],two.2⟩,
    price.symm,?_⟩
  rw [eq] at same ⊢
  rcases (g.pattern g.all_rows one).2.2 with all|someCases
  · rw [all.2 l sameLow.symm,all.2 k rfl]
  obtain ⟨len,y,_,_,rule⟩ := someCases
  rw [(rule l sameLow.symm).1,(rule k rfl).1]
  have lift : Run.width k a p+2=Run.level k a p := by have := (room g hit).1;omega
  rw [lift,same]

theorem copy (g : Shape a n p) (hit : Seed k a d) (pair : Paired a d k l) :
    Seed l a d ∧ Run.cost l a=Run.cost k a ∧ loss (cleared l) a d=loss (cleared k) a d := by
  obtain ⟨x,large,aux⟩ := representatives a k (precision a (Run.cost k a) d)
  obtain ⟨there,equal,drop⟩ := near_loss g hit large aux
  have rem := (aux.reduce (by unfold precision;omega : d ≤ precision a (Run.cost k a) d)).partner pair
  obtain ⟨target,price,paid⟩ := same_place g there rem
  exact ⟨target,price.trans equal,paid.trans drop⟩

theorem right_three (g : Shape a n p) (lo : a < 2^d) :
    symbol k (a+2^d) (d+1)=3 ↔ Seed k a d ∧ loss (cleared k) a d=0 := by
  have := Flow.balance k lo
  have := g.cap lo k
  constructor
  · intro high
    exact ⟨⟨lo,by omega,by omega⟩,by omega⟩
  · rintro ⟨⟨_,top,empty⟩,kept⟩
    omega

/-- Exactly d low bits suffice to reflect every loss decision at
    depth d, including an index three sent to the right. -/
theorem reflect (g : Shape a n p) (lo : a < 2^d) (pair : Paired a d k l) :
    (Seed k a d ↔ Seed l a d) ∧
    loss (cleared k) a d=loss (cleared l) a d ∧
    (symbol k (a+2^d) (d+1)=3 ↔ symbol l (a+2^d) (d+1)=3) := by
  have eq : Seed k a d ↔ Seed l a d :=
    ⟨fun h => (copy g h pair).1,fun h => (copy g h pair.flip).1⟩
  have drop : loss (cleared k) a d=loss (cleared l) a d := by
    by_cases seed : Seed k a d
    · exact (copy g seed pair).2.2.symm
    have old : 4 ≤ d := by have := g.depth_bound lo;have := g.gap;have := g.length;omega
    rw [(last_two le_rfl lo old (g.cap lo k) seed).2.2,
      (last_two le_rfl lo old (g.cap lo l) (mt eq.mpr seed)).2.2]
  exact ⟨eq,drop,by rw [right_three g lo,right_three g lo,eq,drop]⟩

end Stripes.Reflection
