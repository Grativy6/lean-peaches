import CentralFork

noncomputable section
namespace ForkRead
open Stripes Stripes.Density Stripes.View Window.Settling

def input (t : ℕ) := B+2^46*t
def parent (t : ℕ) := size (input t) A 47
def left (t : ℕ) := size (input t) A 48
def right (t : ℕ) := size (input t) R 48
def codeL (t : ℕ) := (t+3)/4+(1-t%2)
def codeR (t : ℕ) := (t+1)/4+t%2
def decode (l r : ℕ) := 2*(l+r)-(if r<l then 2 else 3)

theorem class_of (t : ℕ) : input t % 2^46 = B := by
  rw [input,Nat.add_mul_mod_self_left]
  decide

theorem original (t : ℕ) :
    symbol (input t) A 47=2 ∧ loss (cleared (input t)) A 47=0 ∧
    (symbol (input t) A 48=2 ↔ input t % 2^47=B) :=
  same_parent (class_of t)

theorem table (t : ℕ) :
    samples (input t) A 47 = (t+1)/2 ∧
    samples (input t) A 48 = (t+3)/4 ∧
    samples (input t) R 48 = (t+1)/4 := by
  unfold samples rank input A B R
  split_ifs <;> omega

theorem flag (t : ℕ) :
    symbol (input t) A 48 = 1+(1-t%2) ∧ symbol (input t) R 48=1+t%2 := by
  by_cases e : t%2=0
  · have h : input t % 2^47=B := by unfold input B;omega
    obtain ⟨_,_,l,r,_⟩ := fork_left h
    omega
  · have h : input t % 2^47=U := by unfold input B U;omega
    obtain ⟨_,_,l,r,_⟩ := fork_right h
    omega

theorem numbers (t : ℕ) :
    parent t=(t+1)/2+1 ∧ left t=codeL t ∧ right t=codeR t := by
  obtain ⟨p,_,_⟩ := original t
  obtain ⟨l,r⟩ := flag t
  obtain ⟨x,y,z⟩ := table t
  have a := symbol_eq (k:=input t) (by decide : A < 2^47)
  have b := symbol_eq (k:=input t) (by decide : A < 2^48)
  have c := symbol_eq (k:=input t) (by decide : R < 2^48)
  unfold parent left right codeL codeR
  omega

theorem conserve (t : ℕ) : parent t=left t+right t := by
  obtain ⟨p,l,r⟩ := numbers t
  unfold codeL at l
  unfold codeR at r
  omega

theorem ordered (t : ℕ) : decode (left t) (right t)=t := by
  obtain ⟨_,l,r⟩ := numbers t
  rw [l,r]
  unfold codeL codeR decode
  split <;> omega

theorem turn (t : ℕ) : right t < left t ↔ t%2=0 := by
  obtain ⟨_,l,r⟩ := numbers t
  rw [l,r]
  unfold codeL codeR
  omega

theorem named (k : ℕ) (H : k%2^46=B) :
    input (decode (size k A 48) (size k R 48))=k := by
  have e : input (k/2^46)=k := by
    rw [input,←H,Nat.mod_add_div]
  have h := congrArg input (ordered (k/2^46))
  unfold left right at h
  rwa [e] at h

end ForkRead


namespace ForkRead

def tie (t : ℕ) := left t=right t

theorem cases4 (t : ℕ) :
    ∃ j, (t=4*j ∧ left t=j+1 ∧ right t=j) ∨
      (t=4*j+1 ∧ left t=j+1 ∧ right t=j+1) ∨
      (t=4*j+2 ∧ left t=j+2 ∧ right t=j) ∨
      (t=4*j+3 ∧ left t=j+1 ∧ right t=j+2) := by
  refine ⟨t/4,?_⟩
  obtain ⟨_,l,r⟩ := numbers t
  simp only [l,r,codeL,codeR]
  have z : t%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : t%4
  · left
    have : t%2=0 := by omega
    omega
  · right;left
    have : t%2=1 := by omega
    omega
  · right;right;left
    have : t%2=0 := by omega
    omega
  · right;right;right
    have : t%2=1 := by omega
    omega

theorem tie_iff (t : ℕ) : tie t ↔ t%4=1 := by
  unfold tie
  obtain ⟨j,h⟩ := cases4 t
  rcases h with h|h|h|h <;> omega

theorem forgotten (t u : ℕ) (lt : t < u) :
    (left t=right u ∧ right t=left u) ↔ t%4=3 ∧ u=t+1 := by
  obtain ⟨j,h⟩ := cases4 t
  obtain ⟨i,e⟩ := cases4 u
  rcases h with h|h|h|h <;> rcases e with e|e|e|e <;> omega

theorem exchange (t u : ℕ) (lt : t < u) :
    ((left t=left u ∧ right t=right u) ∨ (left t=right u ∧ right t=left u)) ↔
    t%4=3 ∧ u=t+1 := by
  have h : ¬(left t=left u ∧ right t=right u) := by
    rintro ⟨a,b⟩
    have e := ordered t
    rw [a,b,ordered] at e
    omega
  rw [or_iff_right h]
  exact forgotten t u lt

theorem parent_pair (t u : ℕ) (lt : t<u) :
    parent t=parent u ↔ t%2=1 ∧ u=t+1 := by
  rw [(numbers t).1,(numbers u).1]
  omega

theorem price (w : ℕ) :
    (∀ i j, parent i=parent j → i%2^w=j%2^w → i=j) ↔ 1≤w := by
  constructor
  · intro H
    by_contra! low
    have e := H 1 2 ((parent_pair 1 2 (by decide)).mpr (by decide)) (by rw [show w=0 by omega];decide)
    omega
  · intro H i j p a
    have same : i ≡ j [MOD 2^1] :=
      Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 H) (show i ≡ j [MOD 2^w] from a)
    change i%2=j%2 at same
    rw [(numbers i).1,(numbers j).1] at p
    omega

end ForkRead
