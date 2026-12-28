import Price
namespace Clerk
open Thumb
def agree (e : Bool) (d w k : Nat) (x y : Tags) :=
  ∀ v, visible d w v → needed e k x v → needed e k y v →
    ∀ b, truth k x v b ↔ truth k y v b
def together (e : Bool) (d a b : Nat) :=
  a=b ∨ (e=false ∧ a+b<d)
variable {x y : Tags} {e : Bool} {d w k s m a : Nat}

theorem flip (h : agree e d w k x y) : agree e d w k y x :=
  fun v g j l b => (h v g l j b).symm

theorem clash (p : allowed w k s m x) (q : allowed w k s m y)
    (lt : level d k (spent x) < level d k (spent y))
    (need : e=true ∨ d ≤ level d k (spent x) + level d k (spent y)) :
    ¬agree e d w k x y := by
  let r := level d k (spent y)
  have hd : r ≤ d := Nat.min_le_left _ _
  let v := panel r (d-r) w
  obtain ⟨yes,no,emp,len⟩ := panel_counts r (d-r) w
  have base : visible d w v := ⟨by unfold v;omega,emp⟩
  have ny : truth k y v false := (board_cost q base false).mpr (Nat.le_of_eq yes)
  have hx : needed e k x v := by
    rcases need with h|h
    · exact Or.inl h
    refine Or.inr ⟨true,(board_cost p base true).mpr ?_⟩
    change votes false (panel r (d-r) w) ≤ _
    rw [no];omega
  intro same
  have nx := (same v base hx (Or.inr ⟨false,ny⟩) false).mpr ny
  have bad : votes true (panel r (d-r) w) ≤ level d k (spent x) := (board_cost p base false).mp nx
  rw [yes] at bad
  omega

theorem agree_iff (p : allowed w k s m x) (q : allowed w k s m y) :
    agree e d w k x y ↔ together e d (level d k (spent x)) (level d k (spent y)) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy (level d k (spent x)) (level d k (spent y)) with l|eq|r
    · have u := mt (clash (e:=e) p q l) (fun nh => nh h)
      cases e <;> unfold together <;> simp at u ⊢ <;> omega
    · exact Or.inl eq
    · have u := mt (clash (e:=e) q p r) (fun nh => nh (flip h))
      cases e <;> unfold together <;> simp at u ⊢ <;> omega
  · intro h v base j l b
    rw [board_cost p base,board_cost q base]
    rcases h with eq|⟨rfl,lt⟩
    · rw [eq]
    obtain ⟨c,hc⟩ := j.resolve_left (by decide)
    obtain ⟨f,hf⟩ := l.resolve_left (by decide)
    rw [board_cost p base] at hc
    rw [board_cost q base] at hf
    have := tally v
    unfold visible at base
    cases b <;> cases c <;> cases f <;> simp at hc hf ⊢ <;> omega

theorem same_tag {send : Tags → Nat} {read : Nat → Board → Bool → Bool}
    (g : works e d w k s m a send read)
    (p : allowed w k s m x) (q : allowed w k s m y) (eq : send x = send y) :
    agree e d w k x y := by
  intro v base i j b
  rw [← (g _ p).2 v base i b,eq,(g _ q).2 v base j b]

/-- A correct blind code discloses the refusal count in this whole family. -/
def leaks (r : Nat) :=
  ∀ a send read, works false (2*r) r (2*r) r 0 a send read →
    ∀ x y, allowed r (2*r) r 0 x → allowed r (2*r) r 0 y →
    send x = send y → spent x = spent y

theorem disclosure (r : Nat) : leaks r := by
  intro b send read g u v x y e
  have z := (agree_iff x y).mp (same_tag g x y e)
  have l := limits x
  have h := limits y
  unfold high at l h
  unfold together level at z
  omega

theorem without_votes (r : Nat) :
    price false (2*r) r (2*r) r 0 = r+1 := by
  unfold price lo hi signal floorAt level low high
  simp only [Bool.false_eq_true,ite_false]
  split <;> omega

theorem contradiction (r : Nat) : price false (2*r) r r r 0 = 1 ∧
    price true (2*r) r r r 0 = r+1 := by
  unfold price lo hi signal floorAt level low high
  simp only [Bool.false_eq_true,ite_false,ite_true]
  split <;> omega

theorem sample : price false 3 2 3 1 1 = 3 ∧ price true 3 2 3 1 1 = 3 := by decide
end Clerk
