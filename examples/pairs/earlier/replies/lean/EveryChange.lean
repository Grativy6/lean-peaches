import Sharp
namespace Swings
open OneMore.Swap
variable {d h w : Int}

theorem winners (ld : 2≤d) (lh : 2≤h) (ok : within d h w) :
    Best (old d h w) 2 ∧ Best (new d h w) 5 := by
  have t0 := scores d h w
  have laterPair (t : Nat) (bound : 6≤t) :
      old d h w t<old d h w 2 ∧ old d h w t<new d h w 5 := by
    have e := tailScore d h w (t-6)
    rw [show 6+(t-6)=t by omega] at e
    obtain ⟨rise,sum,_⟩ := remainder _ _ (member ld lh ok)
    have endpoints : (List.take (t-6) (extra d h w)).sum≤0 ∨
        (List.take (t-6) (extra d h w)).sum≤(extra d h w).sum := endBest rise _
    change fill d h w+(extra d h w).sum=0 at sum
    have := later (toll d h) (extra d h w) (t-6)
    unfold within at ok
    unfold fill high at sum
    unfold high at e t0
    omega
  have common (t : Nat) (x : t≠2) (y : t≠5) : new d h w t=old d h w t := by
    have z := exactLog d h w t
    rw [ite_eq_right (show t≠1+1 from x),ite_eq_right (show t≠4+1 from y)] at z;omega
  unfold within at ok
  unfold high at t0
  constructor
  · intro t tne
    by_cases ex : 6≤t
    · exact (laterPair t ex).1
    have choices : t=0 ∨ t=1 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl <;> omega
  · intro t tne
    by_cases early : t=2
    · subst t;omega
    rw [common t early tne]
    by_cases ex : 6≤t
    · exact (laterPair t ex).2
    have choices : t=0 ∨ t=1 ∨ t=3 ∨ t=4 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> omega

def possible (d h w : Int) :=
  ∃ (c i j : Nat) (f : Feed), apart i j ∧ Valid f ∧
    Best (net c f) (i+1) ∧ Best (net c (edit f i j)) (j+1) ∧
    log (net c f) (net c (edit f i j)) i j d h ∧
    outcome (net c f) (net c (edit f i j)) i j=w

theorem realize (ld : 2≤d) (lh : 2≤h) (ok : within d h w) : possible d h w := by
  obtain ⟨left,right⟩ := winners ld lh ok
  have diff : outcome (old d h w) (new d h w) 1 4=w := by
    change new d h w 5-old d h w 2=w;have := scores d h w;omega
  exact ⟨toll d h,1,4,start d h w,by unfold apart;omega,(valid ld lh ok).1,
    left,right,exactLog _ _ _,diff⟩

theorem sharp (d h w : Int) : possible d h w ↔ 2≤d ∧ 2≤h ∧ within d h w := by
  constructor
  · rintro ⟨c,i,j,f,sep,_,a,b,row,rfl⟩
    have lower := limit sep a b
    have low := row (i+1)
    have high := row (j+1)
    have ok := fromLog sep a b row
    unfold apart at sep
    simp only [show j+1≠i+1 by omega,↓reduceIte] at low high
    change 2≤dropAt (net c f) (net c (edit f i j)) i ∧
      2≤dropAt (net c (edit f i j)) (net c f) j ∧ _ at lower
    unfold dropAt at lower
    exact ⟨by omega,by omega,ok⟩
  · rintro ⟨a,b,ok⟩;exact realize a b ok

theorem three (w : Int) : possible 4 4 w ↔ w = -1 ∨ w=0 ∨ w=1 := by
  rw [sharp];unfold within;omega

end Swings
