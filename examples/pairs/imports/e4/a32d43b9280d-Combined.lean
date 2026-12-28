import PriceFour

namespace Lamps.Four

def together (n h q : Nat) := ∃ p,valid n 6 q p ∧ reads h p
def base (v : Word) := if wt v=0 then 0 else 1

variable {n a l : Nat} {p : Plan} {c : Nat → Word}

theorem slice (b : Bool) (G : safe n p) (M : ∀ x,p.pick x<2) (H : Chain 5 a l c) :
    run l (fun i => ind (rows n p) (b::c i)) ≤ 3 := by
  apply separate (paint:=fun i => paint n p 2 (b::c i))
  · intros; apply small
  · intro i _ _
    have := M (b::c i)
    unfold paint
    split <;> omega
  intro i j I J X Y
  obtain ⟨A,D⟩ := bridge G (found.mp X) (found.mp Y)
    (extend (fun h => h) (H.nest i j (by omega) J)) (different H I J b)
  unfold paint
  simp only [A,Bool.false_eq_true,ite_false]
  split
  · exact Nat.ne_of_gt (M _)
  · rename_i Z
    intro E
    rw [E] at Z
    exact Z D

theorem pair_price {f : Score} (S : ∀ x, f x≤1) (T : thin (twice f)) (H : Chain 5 a l c) :
    run l (fun i => f (false::c i)+f (true::c i)) ≤ l+1 := by
  refine Nat.le_trans (m:=run l (fun i => 1+twice f (c i))) ?_ ?_
  · have h (i) : f (false::c i) + f (true::c i) ≤ 1 + twice f (c i) := by
      have A := S (false::c i)
      have B := S (true::c i)
      unfold twice
      split <;> omega
    have mono (k : Nat) (u v : Nat → Nat) (e : ∀ j, u j≤v j) : run k u ≤ run k v := by
      induction k generalizing u v with
      | zero => exact Nat.le_refl _
      | succ k ih => exact Nat.add_le_add (e 0) (ih _ _ (fun i => e (i+1)))
    exact mono l _ _ h
  · rw [run_add]
    apply Nat.add_le_add (unitSum (fun _ _ => Nat.le_refl _))
    apply separate (paint:=fun _ => 0)
    · intros; unfold twice; split <;> decide
    · intros; decide
    intro i j I J X Y
    have N : c i≠c j := by
      intro eq
      have E := (H.size i (by omega)).2
      rw [eq,(H.size _ J).2] at E
      omega
    have := T _ _ (H.nest _ _ (by omega) J) N Y
    omega

theorem budget (U : together n 1 2) : n≤41 := by
  obtain ⟨p,⟨W,L,C⟩,R⟩ := U
  let f := ind (rows n p)
  have G := necessary C
  have E : mass 6 f=n := by
    refine (number (unique_rows G) ?_).trans (count n p)
    intro x M
    rw [←(get M).2]
    exact W _ (get M).1
  rw [←E]
  change mass 5 (fun x => f (false::x)+f (true::x)) ≤ mass 5 (fun x => base x + light 5 0 x)
  apply compare_cube
  intro a l c H
  by_cases u : l=0
  · subst l; exact Nat.le_refl _
  have D := H.center
  rw [run_add,run_add]
  have Y : 1≤run l (fun i => light 5 0 (c i)) := by
    apply segment (b:=3-a) (by omega)
    intro i I J
    have W := (H.size i (by omega)).2
    apply Nat.le_of_eq
    symm
    apply active
    change 3≤wt (c i) ∧ wt (c i)≤3
    omega
  have Z : min 5 l≤run l (fun i => base (c i)) := by
    apply segment (b:=l-5) (by omega)
    intro i I J
    have W := (H.size i (by omega)).2
    unfold base
    split <;> omega
  have Q := slice false G L H
  have P := slice true G L H
  have A := pair_price (f:=f) (small _) (extra G R) H
  rw [run_add] at A
  unfold f at *
  omega

end Lamps.Four
