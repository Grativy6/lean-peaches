import Memory

/- Sharpness for support only. This counter is supplied the horizon,
   so it measures the implementation cost. It does not select when to stop. -/
noncomputable section
namespace Meter
open Pattern Flow Moving GapWord Earned Memory
variable {w : Rates} {N d : ℕ}

def tick (d i : ℕ) : Fin (d+1) := ⟨min i d,by omega⟩

def counter (d : ℕ) : Machine (Fin (d+1)) where
  start x := x = tick d 0
  hold x y := y = tick d (x.val+1)
  fire x := x.val < d

theorem reaches (i : ℕ) (x : Fin (d+1)) :
    reach (counter d) i x ↔ x=tick d i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have update : tick d ((tick d i).val+1)=tick d (i+1) := by
      apply Fin.ext
      simp only [tick]
      omega
    constructor
    · rintro ⟨y,h,k⟩
      rw [(ih y).mp h] at k
      exact k.trans update
    intro e
    exact ⟨_,(ih _).mpr rfl,e.trans update.symm⟩

theorem fires (i : ℕ) : may (counter d) i ↔ i<d := by
  simp only [may,reaches,exists_eq_left]
  change min i d < d ↔ i < d
  omega

theorem realizes (h : Law w) (s : stops w (N+d)) (quiet : 0<w (N+d) 0) :
    follows (counter d) w N := by
  constructor
  · intro i
    have live : 0 < w (N+i) 0 := by
      rcases le_total i d with le|ge
      · exact quiet.trans_le (decreases h (Nat.zero_le _) (by omega))
      have keep (n : ℕ) (l : N+d≤n) : w n 0=w (N+d) 0 := by
        induction n,l using Nat.le_induction with
        | base => rfl
        | succ n l ih => linarith only [ih,Flow.split h n 0 (by omega),s.2.2 n l]
      rwa [keep _ (by omega)]
    exact ⟨fun _ => live,fun _ => ⟨tick d i,(reaches i _).mpr rfl⟩⟩
  intro i
  rw [fires]
  constructor
  · intro l
    exact s.2.1.trans_le (Report.move_before h (by omega))
  intro p
  by_contra! le
  exact p.ne' (s.2.2 _ (by omega))

theorem exact_price {b D : ℕ} (a : optimal w b N D) :
    follows (counter (b+3)) w N ∧
    ∀ (S : Type) [Fintype S] (m : Machine S), follows m w N →
      Fintype.card (Fin (b+4)) ≤ Fintype.card S := by
  have cut : stops w (N+(b+3)) := by rw [← add_assoc];exact final_change a
  have q : 0<w (N+(b+3)) 0 := by rw [← add_assoc];exact (ends a).2.2.1
  refine ⟨realizes a.1.1 cut q,?_⟩
  intro S fin m f
  simpa only [Fintype.card_fin] using required m f a

end Meter
