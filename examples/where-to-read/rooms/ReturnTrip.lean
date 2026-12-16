import Forever
import AfterFour
import TenCases

/-! A clean preceding reading would make the last reading itself the
target. The loop of incompatible binary choices concerns the larger
class of histories, including readings that retain other factors. -/
namespace PrimeWorkshop.ReturnTrip
open Handle
open CleanPeaches.CorpusReceipt

def CleanAt (d : ℕ) := {w : Case // gap w = d ∧ prior w = 1}

theorem clean_value (w : Case) (h : prior w = 1) : current w = w.p := by
  have eq := answer w
  rwa [fresh,h,Nat.gcd_one_left,Nat.div_one] at eq

theorem no_hint (d : ℕ) :
    Decodes (fun w : CleanAt d => current w.val) (fun w => w.val.p) (fun _ => ()) :=
  ⟨fun y => y.val.1,fun w => clean_value w.val w.property.2⟩

theorem one_choice (x y : Case) (eq : current x = current y)
    (diff : x.p ≠ y.p) : prior x ≠ 1 ∨ prior y ≠ 1 := by
  by_contra! h
  exact diff ((clean_value x h.1).symm.trans (eq.trans (clean_value y h.2)))

#print axioms no_hint
end PrimeWorkshop.ReturnTrip
