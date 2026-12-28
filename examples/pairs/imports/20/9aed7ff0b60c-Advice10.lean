import Prize10
namespace Window.Digit
open Finset Seven BinarySlices.Ticket

-- The reader always knows the size. The scorer may be told nothing,
-- one specified bit of the size, or which of the four phases occurred.
abbrev Maker := ℕ → Weights
abbrev Hint := ℕ → ℕ
def silent : Hint := fun _ => 0
def flag (h : ℕ) := if h=2 ∨ h=8 then 1 else 0
def reveal : Hint := id
def fits (m : ℕ) (i : Model) : Option ℕ → Prop
  | none => True
  | some x => present m i x
def read (w : Weights) (m : ℕ) (i : Model) : Option ℕ → ℕ
  | none => total w m i
  | some x => after w m i x
def robust (q : ℕ) (w : Weights) (m : ℕ) := ∀ (i j : Model) (x y : Option ℕ),
  fits m i x → fits m j y → read w m i x % q=read w m j y % q → i=j
def plan (q : ℕ) (t : Hint) (g : Maker) :=
  ∀ k : ℕ,1≤k → robust q (g (t (2^k%10))) (2^k)
def budget (t : Hint) (n : ℕ) := ∃ q, 0<q ∧ q≤n ∧ ∃ g, plan q t g

variable {w : Weights} {q h : ℕ} {t : Hint} {g : Maker}

theorem needed_phase (ok : plan q t g) (e : phase h) : passes q (g (t h)) h := by
  intro i j x y lx ly s
  obtain ⟨k,p,rfl,b⟩ := later e
  have u := available i b lx
  have v := available j b ly
  apply ok k p i j (some (20+x)) (some (20+y)) u v
  apply (exchange _ _ (lower p) u v).mpr
  rwa [show (20+x)%10=x by omega,show (20+y)%10=y by omega]

theorem always (zero : w 0=0) {m : ℕ} (lo : 2≤m) (i : Model)
    {z : Option ℕ} (hit : fits m i z) :
    ∃ x,present m i x ∧ read w m i z=after w m i x := by
  cases z with
  | some x => exact ⟨_,hit,rfl⟩
  | none =>
    have a : present m i 0 := by
      have := bounds lo i
      rw [present,Seven.present];omega
    refine ⟨0,a,?_⟩
    have e := (row _ i).sum_erase_add (fun u=>w (u%10)) a
    rw [Nat.zero_mod,zero,Nat.add_zero] at e
    exact e.symm

theorem enough (a : ∀ h,phase h → g (t h) 0=0 ∧ passes q (g (t h)) h) : plan q t g := by
  intro k pk i j x y ux uy eq
  obtain ⟨z,p⟩ := a _ (phase10 pk)
  obtain ⟨s,m,b⟩ := always z (lower pk) i ux
  obtain ⟨u,n,c⟩ := always z (lower pk) j uy
  rw [b,c] at eq
  exact p i j _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    ((exchange _ _ (lower pk) m n).mp eq)

def fixed : Maker := fun _ => price
def informed (a x : ℕ) :=
  if a=1 then
    match x with
    | 2 | 3 => 1
    | 4 | 5 => 12
    | 6 | 7 => 3
    | 8 | 9 => 14
    | _ => 0
  else
    match x with
    | 2 | 3 => 3
    | 4 | 5 => 1
    | 6 | 7 => 14
    | 8 | 9 => 12
    | _ => 0

def precise (h x : ℕ) :=
  if x=h ∨ x=(3*h+1)%10 then 2
  else if x=2*h%10 then 1 else if x=(2*h+1)%10 then 7 else 0

def small_test (q : ℕ) (w : Weights) (h : ℕ) := ∀ (i j : Model) (x y : Fin 10),
  (amount w h i + w x.val)%q = (amount w h j + w y.val)%q → i=j

theorem run_small (ok : small_test q w h) : passes q w h :=
  fun i j x y l r => ok i j ⟨x,l⟩ ⟨y,r⟩

theorem no_hint : plan 20 silent fixed :=
  enough (fun h e => ⟨rfl,safe_twenty h e⟩)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem one_hint : plan 15 flag informed := by
  apply enough
  intro h e
  rcases e with rfl|rfl|rfl|rfl <;>
    exact ⟨rfl,run_small (by unfold small_test;decide +kernel)⟩

theorem full_hint : plan 12 reveal precise := by
  apply enough
  intro h e
  rcases e with rfl|rfl|rfl|rfl <;>
    exact ⟨rfl,run_small (by unfold small_test;decide +kernel)⟩

theorem triple_price (u : ℕ) : budget silent u ↔ 20≤u := by
  constructor
  · rintro ⟨q,p,l,f,h⟩
    exact (minimal p (f 0) ((reduction _ _).mpr (fun _ a => needed_phase h a))).trans l
  · exact fun h => ⟨20,by decide,h,fixed,no_hint⟩
end Window.Digit
