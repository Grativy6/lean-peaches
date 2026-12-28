import OldFineGrid
namespace OldLens
open OldFineGrid
set_option maxHeartbeats 6500000

abbrev Plan := Int → Bool

def Clean (p : Plan) :=
  ∀ i j : Int, Conflict i j → p i = true → p j = true → False
def Nail (k : Int) :=
  k=(1688103492) ∨
  k=(-173230345) ∨
  k=(1688120942) ∨
  k=(-173223200) ∨
  k=(1688163849) ∨
  k=(-173205632) ∨
  k=(1688170209) ∨
  k=(-173203028) ∨
  k=(1688179031) ∨
  k=(-173199416) ∨
  k=(1689405784) ∨
  k=(-172697444) ∨
  k=(1690054737) ∨
  k=(-172432140)
def ShowCut (p : Plan) (k : Int) := p k = true ∨ ¬Nail k

theorem adjacent_law (p : Plan) (j : Int) :
    ShowCut p j ∨ ShowCut p (j+1) := by
  by_cases h : Nail j
  · right;right;unfold Nail at *;omega
  · exact .inl (.inr h)

theorem allowed_law {p : Plan} (ok : Clean p) {i j : Int} (a : ShowCut p i)
    (b : ShowCut p j) : ¬ Conflict i j := by
  intro h
  have pair : Nail i ∧ Nail j := by
    unfold Nail;unfold Conflict at h;omega
  exact ok i j h (a.resolve_right (fun g => g pair.1)) (b.resolve_right (fun g => g pair.2))

theorem clear_law (p : Plan) (i : Int) (h : i=1689000000 ∨ i=1688000000 ∨ i=1692000000 ∨ i=(-174000000) ∨ i=(-172000000)) :
    ShowCut p i := by
  right;unfold Nail;omega
end OldLens
