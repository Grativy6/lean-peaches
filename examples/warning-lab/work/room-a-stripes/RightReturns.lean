import LateAt138

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds Stripes.Continue Deep Window.Settling

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

/-- Both children at a retransmitted pair. Each small check uses a
    short product preceding the two addresses. -/
def pairCheck (x D e c h i : ℕ) :=
  let A := 138+2^D
  observe x e A (D+2) c h i && observe x e (A+2^(D+1)) (D+2) c h i

def afterPair (k D i : ℕ) :=
  symbol k (138+2^D) (D+2)=i ∧ symbol k (138+2^D+2^(D+1)) (D+2)=i

variable {x c h i : ℕ}

theorem pair_sound (old : 138 < 2^D) (small : c < 138+2^D) (low : c ≤ x)
    (pass : pairCheck x D e c h i) (same : k%2^e=x) : afterPair k D (i+1) := by
  rw [pairCheck,Bool.and_eq_true] at pass
  have large : 138+2^D < 2^(D+1) := by rw [pow_succ];omega
  exact ⟨observed_index (by rw [pow_succ 2 (D+1)];omega) small low pass.1 same,
    observed_index (by rw [pow_succ 2 (D+1)];omega) (by omega) low pass.2 same⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem check_even :
    pairCheck evenX 70 78 147 287 1 ∧
    pairCheck 158815308750158134503502 70 78 147 287 1 ∧
    pairCheck 83257445024243811084366 70 77 146 286 0 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem check_odd :
    pairCheck oddX 72 75 146 286 0 ∧
    pairCheck 30079350564627674044475 72 76 147 287 1 ∧
    pairCheck 67858282427584835754043 72 76 147 287 1 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem after_even (rem : k%2^76=evenX) :
    if k%2^77=83257445024243811084366 then afterPair k 70 1 else afterPair k 70 2 := by
  split
  · rename_i yes
    exact pair_sound (by decide) (by decide) (by decide) check_even.2.2 yes
  have pair : k%2^78=evenX ∨ k%2^78=158815308750158134503502 := by unfold evenX at *;omega
  rcases pair with left|right
  · exact pair_sound (by decide) (by decide) (by decide) check_even.1 left
  exact pair_sound (by decide) (by decide) (by decide) check_even.2.1 right

theorem after_odd (rem : k%2^74=oddX) :
    if k%2^75=oddX then afterPair k 72 1 else afterPair k 72 2 := by
  split
  · rename_i yes
    exact pair_sound (by decide) (by decide) (by decide) check_odd.1 yes
  have pair : k%2^76=30079350564627674044475 ∨ k%2^76=67858282427584835754043 := by
    unfold oddX at *;omega
  rcases pair with left|right
  · exact pair_sound (by decide) (by decide) (by decide) check_odd.2.1 left
  exact pair_sound (by decide) (by decide) (by decide) check_odd.2.2 right

end Stripes.Reentry
