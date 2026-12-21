import Fresh

/- A criterion on just the first two conditional choices. A fresh
   controller has no tag from the pre-reset history. Its output can
   read both clocks, and its memory updates on the new gap symbol. -/
noncomputable section
namespace Reset
open GapWord Pattern Flow Hidden Projection Device Earned Fresh TruePair Loss
variable {S : Type} {m : Box S} {μ : Tree} {w : Rates} {N D : ℕ}

def firstTwo (μ : Tree) (N : ℕ) := localAt μ N ∧ localAt μ (N+1)

theorem implement (h : Shows μ w) (a : optimal w 0 N D) (t : firstTwo μ N) :
    drives (Realize.box 0) μ N := by
  intro p l u
  have k := scaled h a t.1 t.2 p l
  rw [k u,show true :: (u++p)=(true::u)++p by rfl,k,List.cons_append,
    Realize.implement a p l u,mul_left_comm]

theorem criterion (h : Shows μ w) (a : optimal w 0 N D) :
    (∃ (S : Type) (m : Box S), drives m μ N) ↔ firstTwo μ N :=
  ⟨fun ⟨_,_,g⟩ => ⟨first g,second g⟩,fun t => ⟨_,_,implement h a t⟩⟩

theorem possible {p u : Word} (h : Shows μ w) (alive : 0<μ (u++p)) :
    0<μ p := by
  induction u with
  | nil => exact alive
  | cons d u ih =>
    apply ih
    rw [h.fork (u++p)]
    cases d
    · exact add_pos_of_pos_of_nonneg alive (h.nonneg _)
    exact add_pos_of_nonneg_of_pos (h.nonneg _) alive

theorem share (h : Shows μ w) (a : optimal w 0 N D) (t : firstTwo μ N)
    (p : Word) (l : p.length=N) (e : Bool) :
    (if GapWord.last p=0 then 5 else (4:ℝ)) * μ (swap 1 e ++ p) = μ p := by
  let u := swap 1 e
  have b := (original a).2.2 _ ((in_range p).trans_eq l)
  have x : (D:ℝ)*weight w p=if GapWord.last p=0 then 5 else 4 := by
    rw [weight,l,b]
  have one : (D:ℝ)*weight w (u++p)=1 := by
    rw [weight,List.length_append,Futures.length,Futures.end_gap p 0 e,l,
      show 1+2+N=N+0+3 by omega]
    exact Copies.final_unit a
  have nz : 0<weight w p := Maximin.open_before a.1.1 (final_change a).2.1
    (show p.length<N+0+3 by omega) _ (in_range p)
  rw [← x,scaled h a t.1 t.2 p l u]
  calc
    _ = (D * weight w (u++p)) * (μ p / weight w p * weight w p) := by ring
    _ = μ p := by rw [one,one_mul,div_mul_cancel₀ _ nz.ne']

theorem every (h : Shows μ w) (a : optimal w 0 N D) (t : firstTwo μ N)
    (p : Word) (l : p.length=N) : history μ p 3 ↔ 0<μ p := by
  refine ⟨fun x => possible h ((only _ _).mp x).1,fun pos => (only _ _).mpr ?_⟩
  have live (e : Bool) : 0 < μ (swap 1 e ++ p) :=
    pos_of_mul_pos_right ((share h a t p l e).symm ▸ pos :
      0 < (if GapWord.last p=0 then 5 else (4:ℝ)) * μ (swap 1 e ++ p))
      (by split <;> norm_num)
  exact ⟨live true,live false⟩

end Reset
