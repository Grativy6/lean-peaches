import Catalog
import Odd8191x1
import Odd8191x2
import Odd131071x1
import Odd131071x2
import Odd524287x1
import Odd524287x2

namespace Window.Growing
open Window.K Window.Warning Window.Meters

set_option exponentiation.threshold 5000

def link3 (r s t : List ℕ) :=
  combine (131071*524287) 8191 188220851751604 374655014147404
    (combine 131071 524287 45812722347 22906099031 r s) t
def oldTable := link3 entries131071x1 entries524287x1 entries8191x1
def newTable := link3 entries131071x2 entries524287x2 entries8191x2
def plus29 := combine three 29 3940131061293050 12383269049778154 newTable [0,28]

theorem list_three {n : ℕ} {r s t : List ℕ}
    (a : Listed 131071 r n) (b : Listed 524287 s n) (c : Listed 8191 t n) :
    Listed three (link3 r s t) n := by
  have g := listed_joint (by decide) (by decide) (by decide)
    (by unfold Weights;decide : Weights 131071 524287 45812722347 22906099031) a b
  exact listed_joint (by decide) (by decide) (by decide)
    (by unfold Weights;decide : Weights (131071*524287) 8191 188220851751604 374655014147404) g c

theorem old_places {n : ℕ} (h : ways n 24 ≡ 2^4199 [MOD three]) :
    Listed three oldTable n := by
  apply list_three
  · apply rows131071x1
    exact (h.of_dvd (by decide +kernel : 131071 ∣ three)).trans (by decide +kernel)
  · apply rows524287x1
    exact (h.of_dvd (by decide +kernel : 524287 ∣ three)).trans (by decide +kernel)
  · apply rows8191x1
    exact (h.of_dvd (by decide +kernel : 8191 ∣ three)).trans (by decide +kernel)

theorem new_places {n : ℕ} (h : ways n 24 ≡ 2^4200 [MOD three]) :
    Listed three newTable n := by
  apply list_three
  · apply rows131071x2
    exact (h.of_dvd (by decide +kernel : 131071 ∣ three)).trans (by decide +kernel)
  · apply rows524287x2
    exact (h.of_dvd (by decide +kernel : 524287 ∣ three)).trans (by decide +kernel)
  · apply rows8191x2
    exact (h.of_dvd (by decide +kernel : 8191 ∣ three)).trans (by decide +kernel)

theorem small_pair {n : ℕ} (h : ways n 24 ≡ 1 [MOD 29]) :
    Listed 29 [0,28] n := by
  have f : (List.range 29).all (fun r =>
      decide ((along r 24).2%29=1 → r=0 ∨ r=28))=true := by decide +kernel
  have test := of_decide_eq_true (List.all_eq_true.mp f (n%29)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have g := (mod_coprime (by decide : Odd 29)
    (by decide +kernel : Nat.Coprime 29 (24:ℕ).factorial) (Nat.mod_modEq n 29)).trans h
  have w : (along (n%29) 24).2%29=1 := by rw [along_exact];exact g
  exact ⟨_,by simpa using test w,(Nat.mod_modEq n 29).symm⟩

theorem add_places {n : ℕ} (h : ways n 24 ≡ 2^4200 [MOD four]) :
    Listed four plus29 n :=
  listed_joint (by decide +kernel) (by decide) (by decide)
    (by unfold Weights;decide +kernel : Weights three 29 3940131061293050 12383269049778154)
    (new_places (h.of_dvd (dvd_mul_right _ 29)))
    (small_pair ((h.of_dvd (dvd_mul_left _ three)).trans (by decide +kernel)))

end Window.Growing
