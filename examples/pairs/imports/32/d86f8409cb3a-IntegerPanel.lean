import PanelIdeal
namespace LastSign.Table

-- f(X) = a + b X + c X (X-17) at X=0,17,34.
-- A concrete integer model with the same three pivot exponents.
abbrev Col := ℤ × ℤ × ℤ
def v0 (u : Col) := u.1
def v1 (u : Col) := u.1 + 17*u.2.1
def v2 (u : Col) := u.1 + 34*u.2.1 + 578*u.2.2

def first (u v : Col) := v0 u + 306*v0 v
def second (u v : Col) := v1 u + 595*v1 v
def last (down : Bool) (u v : Col) := v2 u + (if down then -17 else 17)*v2 v
def allow (x y : Bool) (u v : Col) :=
  (x = true → first u v=0) ∧ (y = true → second u v=0)

def pivot (permit : Col → Col → Prop) (f : Col → Col → ℤ) (n : ℕ) :=
  (∀ u v,permit u v → (17:ℤ)^n ∣ f u v) ∧
    ∃ u v,permit u v ∧ ¬(17:ℤ)^(n+1) ∣ f u v
def bit (x : Bool) : ℕ := if x then 1 else 0
def exp (x y down : Bool) :=
  if down then min (bit x + bit y) 1 else bit x + bit y

theorem first_cost : pivot (fun _ _ => True) first 0 := by
  exact ⟨fun _ _ _ => by simp,⟨(1,0,0),(0,0,0),trivial,by decide⟩⟩

theorem second_cost (x : Bool) : pivot (fun a b => x=true → first a b=0) second (bit x) := by
  cases x
  · exact ⟨fun _ _ _ => by simp [bit],⟨(1,0,0),(0,0,0),by decide,by decide⟩⟩
  constructor
  · intro u v h
    specialize h rfl
    simp [first,second,v0,v1,bit] at *
    omega
  · exact ⟨(0,1,0),(0,0,0),by decide,by decide⟩

theorem last_lower (x y down : Bool) (u v : Col) (ok : allow x y u v) :
    (17:ℤ)^exp x y down ∣ last down u v := by
  cases x <;> cases y <;> cases down <;>
    norm_num [allow,exp,bit,first,second,last,v0,v1,v2] at * <;> omega

theorem last_cost (x y down : Bool) :
    pivot (allow x y) (last down) (exp x y down) := by
  refine ⟨last_lower x y down,?_⟩
  cases x <;> cases y
  · exact ⟨(1,0,0),(0,0,0),by unfold allow;decide,by cases down <;> decide⟩
  · exact ⟨(-17,1,0),(0,0,0),by unfold allow;decide,by cases down <;> decide⟩
  · exact ⟨(0,1,0),(0,0,0),by unfold allow;decide,by cases down <;> decide⟩
  cases down
  · exact ⟨(0,0,1),(0,0,0),by unfold allow;decide,by decide⟩
  · exact ⟨(-612,-34,3),(2,0,0),by unfold allow;decide,by decide⟩

theorem actual :
    first (-612,-34,3) (2,0,0) = 0 ∧ second (-612,-34,3) (2,0,0) = 0 ∧
    last false (-612,-34,3) (2,0,0) = 0 ∧ last true (-612,-34,3) (2,0,0) = -68 := by
  decide

-- Repeat with slopes (18,35,±1), retaining only 0 and 2.
def fresh (down : Bool) (u v : Col) := v2 u + (if down then -1 else 1)*v2 v
def changed (u v : Col) := v0 u + 18*v0 v=0
theorem rescaled :
    pivot changed (fresh false) 1 ∧ pivot changed (fresh true) 0 := by
  constructor
  · constructor
    · intro u v h
      simp [changed,fresh,v0,v2] at *
      omega
    · exact ⟨(0,1,0),(0,0,0),rfl,by decide⟩
  · exact ⟨fun _ _ _ => by simp,⟨(-18,0,0),(1,0,0),by unfold changed;decide,by decide⟩⟩

def score (x y w down : Bool) :=
  289 * bit x * 0 + 17 * bit y * bit x + bit w * exp x y down
def scalar (x y w : Bool) := 17*bit x*bit y + bit w*(bit x + bit y)
def full (x y w : Bool) := bit x * bit y * bit w
theorem complete (x y w : Bool) :
    score x y w false = scalar x y w ∧ score x y w true + full x y w = scalar x y w := by
  cases x <;> cases y <;> cases w <;> decide

theorem clash (x y w : Bool) :
    score x y w false = score x y w true ↔ ¬(x=true ∧ y=true ∧ w=true) := by
  cases x <;> cases y <;> cases w <;> decide

theorem values : score true true true false = 19 ∧ score true true true true = 18 := by
  obtain ⟨down,up⟩ := Peaches.Contact.seventeen
  exact ⟨up,down⟩
end LastSign.Table

namespace LastSign.Table
-- The scaled pair is already decisive. Adding the middle test does not
-- automatically buy another factor. This is an integer calculation.
def freshMiddle (u v : Col) := v1 u + 35*v1 v
def bothChanged (u v : Col) := changed u v ∧ freshMiddle u v = 0
theorem beyond :
    pivot changed freshMiddle 1 ∧ pivot bothChanged (fresh false) 1 ∧
    pivot bothChanged (fresh true) 0 := by
  refine ⟨⟨?_,⟨(0,1,0),(0,0,0),rfl,by decide⟩⟩,
    ⟨fun u v h => rescaled.1.1 u v h.1,?_⟩,⟨fun _ _ _ => by simp,?_⟩⟩
  · intro u v h
    simp [changed,freshMiddle,v0,v1] at *
    omega
  · exact ⟨(-18,-1,0),(1,0,0),by unfold bothChanged changed;decide,by decide⟩
  · exact ⟨(-18,-1,0),(1,0,0),by unfold bothChanged changed;decide,by decide⟩

theorem after_numbers : bothChanged (-18,-1,0) (1,0,0) ∧
    fresh false (-18,-1,0) (1,0,0) = -51 ∧ fresh true (-18,-1,0) (1,0,0) = -53 := by
  unfold bothChanged changed
  decide
end LastSign.Table
