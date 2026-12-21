import Redistribute

/- The absolute minimum. Even when every hidden assignment is
   allowed, the lower bound is attained by whole cases that preserve
   every individual history through the observed gap itself. -/
noncomputable section
namespace OpenForks
open GapWord Pattern Flow Hidden Earned Masks Finset Totals Survivors ArmFloor FreePlan
variable {w : Rates} {N D : ℕ} {x y : Word → ℕ}

theorem real_pair (a : optimal w 0 N D) (g : Game N x y) (p : Word) (l : p.length=N) :
    TruePair.history (Redistribute.tree w N x y) p 3 ↔ x p≠0 ∧ y p≠0 := by
  have h := Redistribute.reads a g
  obtain ⟨u,v⟩ := Redistribute.arms a g p l
  rw [Together.on_both a h p l]
  have pos := Packets.price a
  have mult (t : ℝ) (k : ℕ) (e : (D:ℝ)*t=k) : 0<t ↔ k≠0 := by
    have eq : (0:ℝ)<D*t ↔ 0<t := mul_pos_iff_of_pos_left pos
    rw [e,Nat.cast_pos] at eq
    exact eq.symm.trans Nat.pos_iff_ne_zero
  exact and_congr (mult _ _ u) (mult _ _ v)

theorem rows (a : optimal w 0 N D) (g : Game N x y) (f : ℕ) (l : f≤N) :
    hits (Redistribute.tree w N x y) N f = target N f := by
  refine le_antisymm ?_ (ArmFloor.row (Redistribute.reads a g) a l)
  have cap := (g.right f).common
  have eq : hits (Redistribute.tree w N x y) N f=(shared (byCount N f) x y).card := by
    unfold hits shared
    rw [← Nat.cast_id ((byCount N f).filter (fun p => x p≠0 ∧ y p≠0)).card,
      ← sum_boole]
    apply sum_congr rfl
    intro p m
    simp only [hasPair,real_pair a g p ((by_count _ _ _).mp m).1]
  rwa [eq]

theorem attained (a : optimal w 0 N D) :
    ∃ μ, Shows μ w ∧ (∀ n, Hidden.counted μ n D) ∧
      (∀ p : Word, p.length≤N → μ p=weight w p) ∧
      Survivors.count μ N=ArmFloor.floor N ∧
      ∀ f, f≤N → hits μ N f = target N f := by
  obtain ⟨x,y,g⟩ := exists_game N
  refine ⟨_,Redistribute.reads a g,Redistribute.counted a g,fun p l => ?_,?_,rows a g⟩
  · rw [Redistribute.tree,TwoForks.origin p l,one_mul]
  rw [decompose]
  exact sum_congr rfl fun f m => rows a g f (Nat.le_of_lt_succ (mem_range.mp m))

def counts (w : Rates) (N : ℕ) :=
  {s : ℕ | ∃ μ, Shows μ w ∧ Survivors.count μ N=s}

theorem exact_minimum (m : RoomB.minimum w N D) :
    IsLeast (counts w N) (ArmFloor.floor N) := by
  have a := RoomB.bridge.mp m
  obtain ⟨μ,h,_,_,eq,_⟩ := attained a
  refine ⟨⟨μ,h,eq⟩,?_⟩
  rintro _ ⟨_,g,rfl⟩
  exact ArmFloor.lower g a

theorem general (m : RoomB.minimum w N D) (l : 2≤N) :
    IsLeast (counts w N) (2+(N-N/2)) := by
  rw [← ArmFloor.formula N l]
  exact exact_minimum m

theorem three_prices (m : RoomB.minimum w 16 D) :
    IsLeast (counts w 16) 10 ∧ IsLeast (Sharp.outcomes w 16 D false) 42 ∧
    IsLeast (Sharp.outcomes w 16 D true) 23376 :=
  ⟨general m (by decide),Sixteen.exact m⟩

end OpenForks
