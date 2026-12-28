import Winners

namespace FourWrites
open Wisp

def iffP (p q : Prop) := p ↔ q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬ p
def allB (p : Bool → Prop) := ∀ x, p x
def allWord (p : Nat → Prop) := ∀ w, p w
def first := 76657
def second := 76766
def third := 79105
def fourth := 79324
def named (w : Nat) := w = first ∨ w = second ∨ w = third ∨ w = fourth
def computes := Wisp.ComputesXor
def solves := Wisp.Solves
def bijection := Function.Injective Wisp.pick ∧ Function.Surjective Wisp.pick
def sameFinish (x y : Bool) := snapshot first 4 x y = snapshot third 4 x y
def middle :=
  snapshot first 2 false true = some (true,true,true) ∧
  snapshot third 2 false true = some (false,false,true)

abbrev Index := Fin 4
abbrev Time := Fin 4
abbrev Probe := Bool × Bool × Time × Fin 3
def uninformative (x y : Bool) (t : Time) :=
  ∃ i j : Index, i ≠ j ∧
    snapshot (pick i).val (t.val+1) x y = snapshot (pick j).val (t.val+1) x y
def allTime (p : Time → Prop) := ∀ i, p i
def allTap (p : Probe → Prop) := ∀ x y t r, p (x,y,t,r)
def read (p : Probe) (i : Index) :=
  let s := (snapshot (pick i).val (p.2.2.1.val+1) p.1 p.2.1).getD (false,false,false)
  match p.2.2.2.val with
  | 0 => s.1
  | 1 => s.2.1
  | _ => s.2.2
def early (p : Probe) :=
  p.2.2.1.val = 1 ∧ p.2.2.2.val < 2 ∧ (p.1 && p.2.1) = false
def late (p : Probe) :=
  p.2.2.1.val = 2 ∧ p.2.2.2.val = 2 ∧ (p.1 && p.2.1) = true
def separates (f g : Index → Bool) := ∀ i j, f i = f j → g i = g j → i = j
def pair (p q : Probe) := separates (read p) (read q)
def sameInput (p q : Probe) := p.1 = q.1 ∧ p.2.1 = q.2.1
def startRead := read (false,true,1,0)
def follow (i : Index) :=
  if startRead i then read (false,true,2,1) i else read (false,true,2,0) i
def adaptive := separates startRead follow

open ReceiptRows
def raw (w : Nat) (r : Rows) :=
  (execute w (decide (r.2.1 < r.1.1)) (decide (r.2.2 < r.1.2))).map (restore (visible r))
def tie := ∀ w, ¬(raw w ((1,3),(2,1)) = some (intact ((1,3),(2,1))) ∧
                   raw w ((1,3),(1,1)) = some (intact ((1,3),(1,1))))

def RowsLaw : Prop :=
allWord (fun w => iffP (solves w) (computes w))

def WinnersLaw : Prop :=
allWord (fun w => iffP (solves w) (named w))

def FourLaw : Prop :=
bijection

def FinishLaw : Prop :=
allB (fun x => allB (fun y => sameFinish x y))

def MiddleLaw : Prop :=
middle

def SingleLaw : Prop :=
allB (fun x => allB (fun y => allTime (fun t => uninformative x y t)))

def PairLaw : Prop :=
allTap (fun p => allTap (fun q =>
  iffP (pair p q) (either (both (early p) (late q)) (both (late p) (early q)))))

def FixedLaw : Prop :=
allTap (fun p => allTap (fun q => deny (both (sameInput p q) (pair p q))))

def AdaptiveLaw : Prop :=
adaptive

def TieLaw : Prop :=
tie

theorem rows_law : RowsLaw := by
  exact Wisp.solves_iff_xor

theorem winners_law : WinnersLaw := by
  intro w
  have exactList : w ∈ Wisp.winners ↔ named w := by simp [winners, named, first, second, third, fourth]
  exact (Wisp.winners_iff w).trans exactList

theorem four_law : FourLaw := by
  exact Wisp.exactly_four

theorem finish_law : FinishLaw := by
  exact Wisp.same_finish

theorem middle_law : MiddleLaw := by
  exact Wisp.different_middle

theorem tie_law : TieLaw := by
  intro w h
  have a : (execute w false true).map (restore (visible ((1,3),(2,1)))) =
      some (intact ((1,3),(2,1))) := h.1
  have b : (execute w false true).map (restore (visible ((1,3),(1,1)))) =
      some (intact ((1,3),(1,1))) := h.2
  cases e : execute w false true with
  | none => rw [e] at a; contradiction
  | some bit =>
    rw [e] at a b
    cases bit
    · have bad : some ((1,1),(2,3)) = some ((1,3),(2,1)) := a
      exact (by decide : (some ((1,1),(2,3)) : Option Rows) ≠ some ((1,3),(2,1))) bad
    · exact (by decide : (some ((1,3),(1,1)) : Option Rows) ≠ some ((1,1),(1,3))) b

theorem single_law : SingleLaw := by
  intro x y t
  have a : ∀ (i : Time) (a b : Bool),
      snapshot (pick 0).val (i.val+1) a b =
        snapshot (pick (if i.val < 2 then 1 else 2)).val (i.val+1) a b := by decide +kernel
  have ne : ∀ (i : Time), (0:Index) ≠ (if i.val < 2 then 1 else 2) := by decide
  exact ⟨0,_,ne t,a t x y⟩

-- Equality of two rows is unchanged if we complement a whole column.
def signature (f : Index → Bool) := (f 0 ^^ f 1, f 0 ^^ f 2, f 0 ^^ f 3)
abbrev special (f : Index → Bool) := signature f = (false,true,true)
abbrev crossed (f : Index → Bool) := signature f = (true,false,true)
abbrev possible (f : Index → Bool) :=
  special f ∨ crossed f ∨ signature f = (false,false,false) ∨
  signature f = (true,false,false) ∨ signature f = (false,false,true)

set_option maxHeartbeats 1500000 in
theorem shape : ∀ x y t c, let p : Probe := (x,y,t,c)
    possible (read p) ∧ (early p ↔ special (read p)) ∧ (late p ↔ crossed (read p)) := by
  unfold early late possible special crossed
  decide +kernel

def col (a b c d : Bool) (i : Index) :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem represent (f : Index → Bool) : ∃ a b c d, f = col a b c d := by
  refine ⟨f 0,f 1,f 2,f 3,?_⟩
  funext i
  rcases i with ⟨i,h⟩
  match i with
  | 0 | 1 | 2 | 3 => rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 4096 in
theorem distinguish (f g : Index → Bool) (hf : possible f) (hg : possible g) :
    separates f g ↔ (special f ∧ crossed g) ∨ (crossed f ∧ special g) := by
  have t : ∀ a b c d e h i j : Bool,
      let u := col a b c d
      let v := col e h i j
      possible u → possible v →
      (separates u v ↔ (special u ∧ crossed v) ∨ (crossed u ∧ special v)) := by
    unfold separates possible special crossed
    decide +kernel
  obtain ⟨a,b,c,d,rfl⟩ := represent f
  obtain ⟨e,h,i,j,rfl⟩ := represent g
  exact t _ _ _ _ _ _ _ _ hf hg

theorem pair_law : PairLaw := by
  intro x y t c u v s r
  obtain ⟨f,a,b⟩ := shape x y t c
  obtain ⟨g,h,j⟩ := shape u v s r
  exact (distinguish _ _ f g).trans
    (or_congr (and_congr a.symm j.symm) (and_congr b.symm h.symm))

theorem fixed_law : FixedLaw := by
  intro x y t c u v s r h
  obtain ⟨⟨xEq,yEq⟩,ok⟩ := h
  change x = u at xEq
  change y = v at yEq
  subst u v
  rcases (pair_law _ _ _ _ _ _ _ _).mp ok with ⟨a,b⟩|⟨a,b⟩
  · exact Bool.false_ne_true (a.2.2.symm.trans b.2.2)
  · exact Bool.false_ne_true (b.2.2.symm.trans a.2.2)

theorem adaptive_law : AdaptiveLaw := by
  unfold AdaptiveLaw adaptive separates
  decide +kernel

end FourWrites
