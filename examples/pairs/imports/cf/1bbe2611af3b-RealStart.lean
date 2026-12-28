import Budget
import SeventeenBlocks

noncomputable section
namespace Slips.RealStart
open Window.BlockPrice

def lo := 84822
def hi := 85110
def shift (x : Nat) := lo+x
def offset (x : Nat) := x-lo

theorem here (x : Nat) : accepts (shift x) ↔ x<289 := by
  rw [where_start]
  unfold shift lo;omega

theorem invert (x : Nat) : offset (shift x)=x := by
  unfold offset shift
  omega

theorem inside {x} (X : accepts x) : offset x<289 ∧ shift (offset x)=x := by
  rw [where_start] at X
  unfold offset shift lo
  omega

theorem coordinate {i j : Nat} (I : i<17) (J : j<17) :
    accepts (shift (i+17*j)) ∧ offset (shift (i+17*j))%17=i ∧
    offset (shift (i+17*j))/17=j := by
  exact ⟨(Window.BlockPrice.complete _).mpr ⟨⟨i,I⟩,⟨j,J⟩,Nat.add_assoc lo i (17*j)⟩,by rw [invert];omega,
    by rw [invert];omega⟩

theorem total (x : Nat) : accepts x ↔ ∃ i j : Nat,i<17 ∧ j<17 ∧ shift (i+17*j)=x := by
  rw [Window.BlockPrice.complete]
  constructor
  · rintro ⟨i,j,E⟩
    exact ⟨i,j,i.isLt,j.isLt,(Nat.add_assoc lo _ _).symm.trans E⟩
  · rintro ⟨i,j,I,J,E⟩
    exact ⟨⟨i,I⟩,⟨j,J⟩,(Nat.add_assoc lo i (17*j)).trans E⟩

def physical (s r : Nat) (f g : Word) :=
  (∀ x,accepts x → f (offset x)<s ∧ g (offset x)<r) ∧
  (∀ a, Known 17 accepts a → ∃ read : Nat → Nat, ∀ x,a x → read (f (offset x))=x) ∧
  (∃ read : Nat → Nat → Nat, ∀ x,accepts x → read (f (offset x)) (g (offset x))=x)

theorem translate (s r : Nat) (f g : Word) :
    physical s r f g ↔ works 289 17 s r f g := by
  classical
  constructor
  · rintro ⟨F,P,⟨read,R⟩⟩
    have B (i : Nat) (I : i<289) : f i<s ∧ g i<r := by
      have U := F _ ((here i).mpr I)
      rwa [invert] at U
    refine ⟨fun i I => (B i I).1,fun i I => (B i I).2,?_,?_⟩
    · intro a A
      let z (x) := accepts x ∧ a (offset x)=true
      have V : Known 17 accepts z := by
        refine ⟨fun _ H => H.1,?_⟩
        intro x y X Y L
        have H := inside X.1
        have K := inside Y.1
        unfold shift at H K
        have T := A.2 _ _ X.2 Y.2 (by omega)
        omega
      obtain ⟨d,D⟩ := P z V
      refine ⟨fun c => offset (d c),?_⟩
      intro i I
      have M := D (shift i) ⟨(here i).mpr (A.1 i I),by rwa [invert]⟩
      rw [invert] at M
      exact (congrArg offset M).trans (invert _)
    · refine ⟨fun u v => offset (read u v),?_⟩
      intro i I
      have Y := R _ ((here i).mpr I)
      rw [invert] at Y
      exact (congrArg offset Y).trans (invert _)
  · rintro ⟨F,G,P,⟨d,D⟩⟩
    refine ⟨fun _ X => ⟨F _ (inside X).1,G _ (inside X).1⟩,?_,?_⟩
    · intro a A
      let z : Plan := fun i => decide (a (shift i))
      have V : legal 289 17 z := by
        refine ⟨fun i I => (here _).mp (A.1 _ (of_decide_eq_true I)),?_⟩
        intro i j I J L
        have T := A.2 (shift i) (shift j) (of_decide_eq_true I) (of_decide_eq_true J)
          (by unfold shift;omega)
        unfold shift at T
        omega
      obtain ⟨u,U⟩ := P z V
      refine ⟨fun c => shift (u c),?_⟩
      intro x X
      have J := (inside (A.1 x X)).2
      have T : z (offset x)=true := decide_eq_true (by rwa [J])
      exact (congrArg shift (U _ T)).trans J
    · refine ⟨fun u v => shift (d u v),?_⟩
      intro x X
      exact (congrArg shift (D _ (inside X).1)).trans (inside X).2

def two_pass (a b : Nat) := ∃ f g,physical (2^a) (2^b) f g

theorem price (a b : Nat) : two_pass a b ↔ 5≤a ∧ 9≤a+b := by
  have H : two_pass a b ↔ possible 289 17 (2^a) (2^b) := by
    unfold two_pass possible
    simp_rw [translate]
  rw [H,together _ _ _ _ (by decide),←Nat.pow_add]
  have A := (bits a).1
  have B := (bits (a+b)).2
  rw [(seventeen_or_289 _).1] at A
  rw [(seventeen_or_289 _).2] at B
  omega

end Slips.RealStart
