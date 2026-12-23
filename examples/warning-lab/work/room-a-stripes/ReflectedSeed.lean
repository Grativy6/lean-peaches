import ReflectRegular
import RunFamily

noncomputable section
namespace Stripes.Reflection
open Center Run Seeds Frequency Moments

variable {a k l n p d : ℕ}

/-- The reflected allowance may initially be read to more than d
    digits. Both inputs then have the same depth and constant order. -/
theorem near_seed (g : Shape a n p) (hit : Seed k a d) (large : a ≤ l)
    (pair : Paired a (precision a (Run.cost k a) d) k l) :
    Seed l a d ∧ Run.cost l a=Run.cost k a ∧
      High ((w l a:ℚ)-w k a) ((Run.cost k a:ℤ)+2) ∧
      High (moment a l 1-moment a k 1) ((Run.cost k a:ℤ)-d+2) := by
  obtain ⟨le,levelK,high⟩ := (g.criterion hit.1).mp hit
  have reach := g.inside g.all_rows le high
  have e := (g.width_eq k).2
  have narrow : Run.width k a p < d := by have := g.gap;rw [levelK];unfold Run.width level;omega
  have bound : d ≤ Run.cost k a := by
    have h := (g.restrictions k).1
    unfold target at h
    omega
  obtain ⟨weightStep,linearStep⟩ := reflected_orders
    (by have := g.size;omega : 0 < a) pair g.even reach large e narrow rfl bound
  have price : Exact (w k a:ℚ) (Run.cost k a) := by
    simpa only [Run.cost,Nat.cast_add] using weight le
  have other : Exact (w l a:ℚ) (Run.cost l a) := by
    simpa only [Run.cost,Nat.cast_add] using weight large
  have equal : Run.cost l a=Run.cost k a := by
    have now := price.add (weightStep.of_le (by omega))
    rw [add_comm,sub_add_cancel] at now
    exact_mod_cast other.unique now
  refine ⟨(g.criterion hit.1).mpr ⟨large,?_,?_⟩,equal,weightStep,linearStep⟩
  · rw [levelK,level,level,equal]
  · have close := linearStep.of_le (by unfold target;omega : target k a p ≤ (Run.cost k a:ℤ)-d+2)
    have value := close.add high
    rw [sub_add_cancel] at value
    rwa [target,level,equal]

theorem paired_two (g : Shape a n p) {m : ℕ} (pair : Paired a m k l) (le : p ≤ m) :
    High ((w l 2:ℚ)-w k 2) ((p:ℤ)+1) := by
  rw [← Int.cast_sub,show (p:ℤ)+1=((p+1:ℕ):ℤ) by omega,high_int]
  cases a with
  | zero => have := g.size;omega
  | succ a =>
    apply pair.second _ le
    rw [← high_int]
    have eq : (((a:ℤ)-1:ℤ):ℚ)=((a+1:ℕ):ℚ)-2 := by push_cast;ring
    rw [eq]
    exact g.two.high

end Stripes.Reflection
