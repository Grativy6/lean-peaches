import LastDigit

namespace Window.Digit
open Finset Seven BinarySlices.Ticket

abbrev Weights := ℕ → ℕ
def phase (h : ℕ) := h=2 ∨ h=4 ∨ h=8 ∨ h=6
def present (m : ℕ) (i : Model) (x : ℕ) := x∈row m i
def total (w : Weights) (m : ℕ) (i : Model) := ∑ x ∈ row m i, w (x%10)
def missing (w : Weights) (m : ℕ) (i : Model) :=
  w (left m i%10) + w (right m i%10)
def after (w : Weights) (m : ℕ) (i : Model) (x : ℕ) :=
  ∑ u ∈ (row m i).erase x, w (u%10)
def amount (w : Weights) (h : ℕ) (i : Model) :=
  if i=0 then w 1+w (4*h%10) else if i=1 then w h+w ((3*h+1)%10)
  else w (2*h%10)+w ((2*h+1)%10)

def distinct (q : ℕ) (w : Weights) := ∀ k : ℕ,1≤k →
  ∀ (i j : Model) (x y : ℕ),present (2^k) i x → present (2^k) j y →
  after w (2^k) i x % q = after w (2^k) j y % q → i=j

def safe (q : ℕ) (w : Weights) := ∀ h, phase h → ∀ (i j : Model) (x y : ℕ),
    x<10 → y<10 → (amount w h i+w x)%q=(amount w h j+w y)%q → i=j

theorem cost (w : Weights) {m : ℕ} (lo : 2≤m) (i : Model) :
    missing w m i=amount w (m%10) i := by
  have b : right m 0=4*m := by simp [right,left]
  have c : right m 1=3*m+1 := by norm_num [right,left];omega
  have d : right m 2=2*m+1 := by norm_num [right,left];omega
  fin_cases i <;> norm_num [missing,amount,b,c,d,left]
  all_goals congr 1; omega

theorem account (w : Weights) {m : ℕ} (lo : 2≤m) {i : Model} {x : ℕ}
    (ok : present m i x) :
    after w m i x + (amount w (m%10) i + w (x%10)) = ∑ a ∈ full m,w (a%10) := by
  rw [←cost w lo i,add_comm (missing _ _ _),←add_assoc]
  exact (congrArg (· + missing w m i) ((row m i).sum_erase_add (fun u => w (u%10)) ok)).trans
    (Seven.balance lo i (fun a => w (a%10)))

theorem exchange (w : Weights) (q : ℕ) {m : ℕ} (lo : 2≤m) {i j : Model} {x y : ℕ}
    (u : present m i x) (t : present m j y) :
    after w m i x % q = after w m j y % q ↔
    (amount w (m%10) i+w (x%10))%q=(amount w (m%10) j+w (y%10))%q := by
  have eq := (account w lo u).trans (account w lo t).symm
  exact ⟨fun h => Nat.ModEq.add_left_cancel h (congrArg (· % q) eq),
    fun h => Nat.ModEq.add_right_cancel h (congrArg (· % q) eq)⟩

theorem later {h : ℕ} (hh : phase h) :
    ∃ k : ℕ, 1≤k ∧ 2^k%10=h ∧ (2^k=16 ∨ 32≤2^k) := by
  rcases hh with rfl|rfl|rfl|rfl
  · exact ⟨5,by decide⟩
  · exact ⟨6,by decide⟩
  · exact ⟨7,by decide⟩
  · exact ⟨4,by decide⟩

theorem available {m x : ℕ} (i : Model) (big : m=16 ∨ 32≤m) (l : x<10) :
    present m i (20+x) := by
  rw [present,Seven.present]
  unfold right left
  split_ifs <;> omega

theorem reduction (q : ℕ) (w : Weights) : distinct q w ↔ safe q w := by
  constructor
  · intro ok h hh i j x y lx ly e
    obtain ⟨k,pk,rfl,b⟩ := later hh
    have u := available i b lx
    have v := available j b ly
    refine ok k pk i j _ _ u v ((exchange w q (lower pk) u v).mpr ?_)
    rwa [show (20+x)%10=x by omega,show (20+y)%10=y by omega]
  · intro ok k pk i j x y u v e
    exact ok _ (phase10 pk) i j _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      ((exchange w q (lower pk) u v).mp e)

end Window.Digit
