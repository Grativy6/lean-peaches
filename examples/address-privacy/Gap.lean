import Shared

/- A block of k labels fills an interval of exactly k positions.
   If a second copy of the entrance label occurs in the open
   interior, the interval has to be longer. -/
namespace Gap
open Shared Blocks Capacity
variable {k n : Nat}

theorem none_missing {f : Fin k → Nat} {i j : Nat}
    (inj : ∀ a b, f a=f b → a=b)
    (lo : ∀ a, i ≤ f a) (hi : ∀ a, f a ≤ j)
    {z} (l : i≤z) (u : z≤j) (absent : ∀ a, f a ≠ z) : i+k ≤ j := by
  let g := fun x : Fin (k+1) => Fin.cases (motive:=fun _ => Nat) z f x
  have unique : ∀ x y, g x=g y → x=y := by
    intro x y
    cases x using Fin.cases <;> cases y using Fin.cases
    · exact fun _ => rfl
    · exact fun e => False.elim (absent _ e.symm)
    · exact fun e => False.elim (absent _ e)
    · exact fun e => congrArg Fin.succ (inj _ _ e)
  have floor : ∀ x, i≤g x := by
    intro x
    cases x using Fin.cases with
    | zero => exact l
    | succ x => exact lo x
  have roof : ∀ x, g x≤j := by
    intro x
    cases x using Fin.cases with
    | zero => exact u
    | succ x => exact hi x
  have h := span g unique floor roof (by omega)
  omega

theorem empty (pos : 0<k) (tag : Nat → Fin k) (lo : Nat) :
    ∃ x, ∀ z, lo ≤ z → tag z=x → lo+k-1 ≤ z := by
  apply Classical.byContradiction
  intro no
  have h : ∀ x, ∃ z, lo≤z ∧ tag z=x ∧ z<lo+k-1 := by
    intro x
    apply Classical.byContradiction
    intro fail
    exact no ⟨x,fun z l e => Nat.le_of_not_gt (fun u => fail ⟨z,l,e,u⟩)⟩
  let f := fun x => Classical.choose (h x)
  have v : ∀ x, lo≤f x ∧ tag (f x)=x ∧ f x<lo+k-1 := fun x => Classical.choose_spec (h x)
  have inj : ∀ a b, f a=f b → a=b := fun a b eq =>
    (v a).2.1.symm.trans ((congrArg tag eq).trans (v b).2.1)
  have w := span f inj (fun x => (v x).1) (high:=lo+k-2)
    (fun x => by have := (v x).2.2;omega) pos
  have m := (v ⟨0,pos⟩).1
  have g := (v ⟨0,pos⟩).2.2
  omega

theorem second (hk : 2≤k) (tag : Nat → Fin k) (lo : Nat) (x : Fin k) :
    ∃ y, y ≠ x ∧ ∀ z, lo ≤ z → tag z=y → lo+k-2 ≤ z := by
  let alt := fun z => if z=lo+k-2 then x else tag z
  obtain ⟨y,h⟩ := empty (by omega) alt lo
  have ne : y≠x := by
    intro e
    have u := h (lo+k-2) (by omega) (by simp [alt,e])
    omega
  refine ⟨y,ne,?_⟩
  intro z l v
  by_cases eq : z=lo+k-2
  · omega
  have g := h z l (by simp [alt,eq,v])
  omega

theorem height (B : Layout k n) {t} (h : t<n)
    {lo} (l : ∀ x, lo≤B.site t x) :
    lo+k ≤ B.site t (B.edge t)+1 := by
  have := (B.edge t).isLt
  exact span _ (B.unique _ (by omega)) l (B.top t h) (by omega)

theorem room (B : Layout k n) {t} (h : t+1<n) :
    B.site t (B.edge t)+k ≤ B.site (t+1) (B.edge (t+1))+1 :=
  height B h (B.bottom t (by omega))

theorem repeat_cost {B : Layout k n} {tag : Nat → Fin k}
    (r : reads tag B) {t z} (h : t+1<n)
    (after : B.site t (B.edge t)<z)
    (before : z ≤ B.site (t+1) (B.edge (t+1)))
    (copy : tag z=B.edge t) :
    B.site t (B.edge t)+k ≤ B.site (t+1) (B.edge (t+1)) := by
  refine none_missing (B.unique (t+1) (by omega)) (B.bottom t (by omega))
    (B.top _ h) (Nat.le_of_lt after) before ?_
  intro a e
  have x := r (t+1) (by omega) a
  rw [e,copy] at x
  subst a
  rw [B.contact t (by omega)] at e
  omega

end Gap
