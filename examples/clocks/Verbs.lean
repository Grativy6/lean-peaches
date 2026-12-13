/-!
# Can you turn the verb around?
Run with Lean 4 alone using lean --run Verbs.lean
The word check ignores punctuation and case. It says nothing about how
often examples explain equations. We give a second verb an exact meaning.
-/
namespace Verbs

def first := ["evidence","explains","events","often","events","explain","evidence"]
def second := ["examples","explain","equations","often","equations","explain","examples"]
def initials (xs : List String) := xs.flatMap fun s => s.toList.take 1

theorem same_initials :
    initials first = "eeeoeee".toList ∧ initials second = initials first := by decide +kernel

theorem one_s : first.reverse ≠ first ∧ second.reverse = second := by decide +kernel

-- Swapping the two inputs to a relation is always possible.
-- Whether the statement survives the swap depends on the relation.
def swap {α : Type} (r : α → α → Prop) (x y : α) := r y x

theorem twice {α : Type} (r : α → α → Prop) : swap (swap r) = r := rfl

def entails (p q : Nat → Prop) := ∀ n, p n → q n
def E (n : Nat) := n%2=0
def EEE (n : Nat) := E n ∧ E (n/2) ∧ E (n/4)
def multipleOfEight (n : Nat) := n%8=0

theorem one_direction : entails EEE E := fun _ h => h.1

theorem six : E 6 ∧ ¬ EEE 6 := by unfold EEE E; decide +kernel

theorem fails_in_reverse : ¬ swap entails EEE E :=
  fun claim => six.2 (claim 6 six.1)

theorem both_directions : entails EEE multipleOfEight ∧ swap entails EEE multipleOfEight := by
  unfold swap entails EEE E multipleOfEight
  constructor <;> intro n <;> omega

end Verbs

def main : IO Unit := do
  for words in [Verbs.first, Verbs.second] do
    IO.println (String.intercalate " " words)
    IO.println s!"{String.ofList (Verbs.initials words)}  word palindrome = {words.reverse == words}"
  IO.println "6 -> 3. One even step works. Three in a row do not."
  IO.println "Three even steps in a row are equivalent to divisibility by 8."
