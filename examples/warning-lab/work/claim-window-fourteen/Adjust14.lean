import Checks14
import Adjust3For14
import Adjust5For14
import Adjust7For14
import Adjust11For14
import Adjust13For14

noncomputable section
namespace Fourteen
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

private def place (j : Fin 9) (k : Fin 27) : Fin 243 := ⟨j.val+9*k.val,by omega⟩
private def ok (a : Fin 243) :=
  GoodPatch (corr (a9 (sub3 a))) 243 (a.val:ℤ) (adjust3 a).1 (adjust3 a).2
private instance (a : Fin 243) : Decidable (ok a) := by unfold ok; infer_instance

private theorem part0 : ∀ k, ok (place 0 k) := by decide +kernel
private theorem part1 : ∀ k, ok (place 1 k) := by decide +kernel
private theorem part2 : ∀ k, ok (place 2 k) := by decide +kernel
private theorem part3 : ∀ k, ok (place 3 k) := by decide +kernel
private theorem part4 : ∀ k, ok (place 4 k) := by decide +kernel
private theorem part5 : ∀ k, ok (place 5 k) := by decide +kernel
private theorem part6 : ∀ k, ok (place 6 k) := by decide +kernel
private theorem part7 : ∀ k, ok (place 7 k) := by decide +kernel
private theorem part8 : ∀ k, ok (place 8 k) := by decide +kernel

theorem corr3 (a : Fin 243) : GoodPatch (corr (a9 (sub3 a))) 243 (a.val:ℤ)
    (adjust3 a).1 (adjust3 a).2 := by
  have all (j : Fin 9) (k : Fin 27) : ok (place j k) := by
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact part0 k
    · exact part1 k
    · exact part2 k
    · exact part3 k
    · exact part4 k
    · exact part5 k
    · exact part6 k
    · exact part7 k
    · exact part8 k
  let j : Fin 9 := ⟨a.val%9,by omega⟩
  let k : Fin 27 := ⟨a.val/9,by omega⟩
  have eq : place j k = a := Fin.ext (Nat.mod_add_div a.val 9)
  change ok a
  exact eq ▸ all j k

theorem corr5 : ∀ a : Fin 25, GoodPatch (corr (a5 (sub5 a))) 25 (a.val:ℤ)
    (adjust5 a).1 (adjust5 a).2 := by decide +kernel

theorem corr7 : ∀ a : Fin 49, GoodPatch (corr (a7 (sub7 a))) 49 (a.val:ℤ)
    (adjust7 a).1 (adjust7 a).2 := by decide +kernel

theorem corr11 : ∀ a : Fin 11, GoodPatch (corr (a11 a)) 11 (a.val:ℤ)
    (adjust11 a).1 (adjust11 a).2 := by decide +kernel

theorem corr13 : ∀ a : Fin 13, GoodPatch (corr (a13 a)) 13 (a.val:ℤ)
    (adjust13 a).1 (adjust13 a).2 := by decide +kernel

end Fourteen
