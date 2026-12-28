import CutPairs
namespace MoreChecks
open SevenDesk CutPairs

def separates (gs : List Row) :=
  ∀ i j, (∀ g∈gs, g i=g j) → i=j
def protectsAll (gs : List Row) :=
  ∀ x q b c y z, possible x q b y → possible x q c z →
    (∀ g∈gs, SevenDesk.read g y=SevenDesk.read g z) → geometry y z
def tinyTest (gs : List Row) :=
  ∀ x q b c y z, realized y → realized z → possible x q b y → possible x q c z →
    (∀ g∈gs, SevenDesk.read g y=SevenDesk.read g z) → geometry y z

theorem necessary (gs : List Row) (h : tinyTest gs) : separates gs := by
  intro i j same
  obtain ⟨y,z,a,b,tie,answer⟩ := rivals i j
  exact tie (agreement a.1 b.1 (h _ _ _ _ _ _ y z a b fun g mem => (answer g).mpr (same _ mem)))

theorem sufficient (gs : List Row) (ok : separates gs) : protectsAll gs := by
  intro x q b c y z a h both
  obtain ⟨i,yi,_⟩ := restore a
  obtain ⟨j,zj,_⟩ := restore h
  have eq : y=z := by
    rw [yi,zj]
    by_cases zero : total x=0
    · funext s; simp [bump,zero]
    have same (g) (m : g∈gs) : g i=g j := by
      have e := both g m
      rw [yi,zj,SevenDesk.price,SevenDesk.price] at e
      exact mul_left_cancel₀ (neg_ne_zero.mpr zero)
        (show (-total x)*g i=(-total x)*g j by omega)
    rw [ok i j same]
  exact fun j _ => congrFun eq j

theorem price (gs : List Row) : protectsAll gs ↔ separates gs :=
  ⟨fun h => necessary gs (fun _ _ _ _ _ _ _ _ => h _ _ _ _ _ _),sufficient gs⟩

def six := [mark 1 (-1) 0 0,mark 1 0 (-1) 0,mark 1 0 0 (-1),
  mark 0 1 (-1) 0,mark 0 1 0 (-1),mark 0 0 1 (-1)]
def three := [mark 0 1 (-2) 1,mark 1 (-2) 0 1,mark 1 (-2) 1 0]
def two := [mark 0 1 (-3) 2,mark 1 (-1) (-2) 2]
def one := [mark 1 (-2) (-2) 3]

theorem examples : protectsAll six ∧ protectsAll three ∧ protectsAll two ∧ protectsAll one := by
  refine ⟨sufficient _ ?_,sufficient _ ?_,sufficient _ ?_,sufficient _ ?_⟩
  all_goals
    intro i j
    simp only [six,three,two,one,List.forall_mem_cons,List.not_mem_nil, false_implies,
      implies_true,and_true]
    cases i <;> cases j <;> decide
end MoreChecks
