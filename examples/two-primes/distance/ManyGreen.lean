import CleanPeaches.Translation.FirstDifferent

/-! Any positive finite number of Green stops. Work with one fixed
question about the first Quiet visit. All later choices are common. -/
namespace PrimeWorkshop.Many
open CleanPeaches.FirstDifferent

variable {X G Q A : Type*}

def least (f : X → ℕ) (x : X) (xs : List X) := xs.foldr (fun y t => min (f y) t) (f x)

theorem minimum (f : X → ℕ) (x : X) (xs : List X) (b : ℕ) :
    least f x xs ≤ b ↔ ∃ y ∈ x::xs, f y ≤ b := by
  induction xs with
  | nil => simp [least]
  | cons y ys ih =>
    unfold least at *
    simp [min_le_iff,ih,or_left_comm]

theorem offer (f : X → ℕ) {x y : X} {xs : List X} (m : y ∈ x::xs) :
    least f x xs ≤ f y := (minimum f x xs _).mpr ⟨y,m,le_rfl⟩

theorem pick (f : X → ℕ) (x : X) (xs : List X) :
    ∃ y ∈ x::xs, f y = least f x xs := by
  obtain ⟨y,m,h⟩ := (minimum f x xs _).mp le_rfl
  exact ⟨y,m,h.antisymm (offer f m)⟩

/-- Subtract the global minimum from the cost of each crossing.
Starting at g, then u, realizes the zero excess on every change. -/
structure Board (G Q : Type*) where
  g : G
  gs : List G
  u : Q
  qs : List Q
  base : ℕ
  edge : G → Q → ℕ
  zero : edge g u = 0

namespace Board
variable (B : Board G Q) (v : Q → A)

def greens := B.g :: B.gs
def quiet := B.u :: B.qs
def paid (x : Q) := least (fun z => B.edge z x) B.g B.gs

def tail : ℕ → G ⊕ Q → ℕ
  | 0,_ => 0
  | n+1,.inl z => least (fun x => B.edge z x + tail n (.inr x)) B.u B.qs
  | n+1,.inr x => least (fun z => B.edge z x + tail n (.inl z)) B.g B.gs

def fare (n : ℕ) (x : Q) := (n+1)*B.base + B.paid x + B.tail n (.inr x)
def returnCost (z : G) (x : Q) := B.paid x + B.edge z x

theorem free (n : ℕ) : B.tail n (.inl B.g) = 0 ∧ B.tail n (.inr B.u) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · rw [tail]
      exact Nat.eq_zero_of_le_zero ((minimum ..).mpr
        ⟨B.u,by simp,by simp [B.zero,ih.2]⟩)
    · rw [tail]
      exact Nat.eq_zero_of_le_zero ((minimum ..).mpr
        ⟨B.g,by simp,by simp [B.zero,ih.1]⟩)

theorem best (n : ℕ) (x : Q) : B.fare n B.u ≤ B.fare n x := by
  have h : B.paid B.u = 0 := Nat.eq_zero_of_le_zero
    ((minimum (fun z => B.edge z B.u) B.g B.gs _).mpr ⟨B.g,by simp,B.zero.le⟩)
  unfold fare
  rw [h,(B.free n).2]
  omega

/-- One actual Green exit of x suffices to compare it with every row.
At the immediate stop use a Green which gave the cheapest first approach. -/
theorem exit (x : Q) (n : ℕ) :
    ∃ z ∈ B.greens, ∀ y, B.returnCost z y ≤ B.returnCost z x → B.fare n y ≤ B.fare n x := by
  cases n with
  | zero =>
    obtain ⟨z,hz,e⟩ := pick (fun z => B.edge z x) B.g B.gs
    change B.edge z x = B.paid x at e
    refine ⟨z,hz,fun y h => ?_⟩
    have py : B.paid y ≤ B.edge z y := offer (fun z => B.edge z y) hz
    unfold returnCost at h
    simp only [fare,tail]
    omega
  | succ n =>
    obtain ⟨z,hz,e⟩ := pick (fun z => B.edge z x + B.tail n (.inl z)) B.g B.gs
    refine ⟨z,hz,fun y h => ?_⟩
    have py := offer (fun z => B.edge z y + B.tail n (.inl z)) hz
    unfold returnCost at h
    simp only [fare,tail]
    omega

variable [DecidableEq A]

def rivals := B.quiet.filter fun x => decide (v x ≠ v B.u)

def keep := B.u :: B.greens.filterMap fun z => (B.rivals v).argmin (B.returnCost z)

theorem size : (B.keep v).length ≤ B.greens.length + 1 := by
  simp only [keep,List.length_cons]
  exact Nat.add_le_add_right (List.length_filterMap_le _ _) _

theorem subset : B.keep v ⊆ B.quiet := by
  intro x m
  rcases List.mem_cons.mp m with rfl|other
  · simp [quiet]
  obtain ⟨z,_,sel⟩ := List.mem_filterMap.mp other
  exact List.mem_of_mem_filter (List.argmin_mem sel)

theorem preserves (n : ℕ) :
    Equivalent (B.fare n) v B.quiet (B.keep v) := by
  intro b e
  constructor
  · rintro ⟨x,m,c,ne⟩
    by_cases atBase : some (v B.u) = e
    · subst e
      have other : v x ≠ v B.u := fun h => ne (congrArg some h)
      have mx : x ∈ B.rivals v := List.mem_filter.mpr ⟨m,decide_eq_true other⟩
      obtain ⟨z,hz,works⟩ := B.exit x n
      cases pickZ : (B.rivals v).argmin (B.returnCost z) with
      | none =>
        rw [List.argmin_eq_none.mp pickZ] at mx
        contradiction
      | some y =>
        have hy := List.argmin_mem pickZ
        have neq : v y ≠ v B.u := of_decide_eq_true (List.mem_filter.mp hy).2
        exact ⟨y,List.mem_cons.mpr (.inr (List.mem_filterMap.mpr ⟨z,hz,pickZ⟩)),
          (works y (List.le_of_mem_argmin mx pickZ)).trans c,fun he => neq (Option.some.inj he)⟩
    · exact ⟨B.u,by simp [keep],(B.best n x).trans c,atBase⟩
  · rintro ⟨x,m,c⟩
    exact ⟨x,B.subset v m,c⟩

#print axioms exit
#print axioms size
#print axioms preserves
end Board
end PrimeWorkshop.Many
