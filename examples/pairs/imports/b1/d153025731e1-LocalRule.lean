import Usage
namespace LocalRule
open Track Edges Orders Usage
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def rank (a : Nat) := if a≤2 then 17-a else 34-a
def choose (a b : Nat) :=
  if a=3 then b == 1 else if b=3 then a != 1 else decide (rank a<rank b)

theorem appears {s : Plan} (V : valid s) (a : Nat) (A : a<17) :
    ∃ i, i≤16 ∧ tag s i=a := by
  have e := (stock_iff s).mp V a A
  have t : a ∈ ledger s := List.count_pos_iff.mp (by omega)
  obtain ⟨i,q,r⟩ := List.mem_map.mp t
  exact ⟨i,Nat.le_of_lt_succ (List.mem_range.mp q),r⟩

theorem small (x : Nat) (h : x≤48) :
    let d := (17-x%17)%17
    (d=1 → x=16 ∨ x=33) ∧ (d=2 → x=15 ∨ x=32) ∧
    (14≤x ∧ x≤30 → (d=3 ↔ x=14)) ∧ (16≤x ∧ x≤32 → (d=3 ↔ x=31)) ∧
    (15≤x ∧ x≤31 → rank d=x) := by
  have t : ∀ j : Fin 49,
      let k := j.val
      let d := (17-k%17)%17
      (d=1 → k=16 ∨ k=33) ∧ (d=2 → k=15 ∨ k=32) ∧
      (14≤k ∧ k≤30 → (d=3 ↔ k=14)) ∧ (16≤k ∧ k≤32 → (d=3 ↔ k=31)) ∧
      (15≤k ∧ k≤31 → rank d=k) := by decide +kernel
  exact t ⟨x,by omega⟩

theorem separated {x : Plan} (X : track x) (i j : Nat) (I : i≤16) (J : j≤16) :
    x i+1≠x j := by
  rcases Nat.lt_or_ge i j with l|l
  · have a := X.2.1 i j (by omega) J
    omega
  · have a := X.2.1 j i l I
    omega

theorem properties {s : Plan} (X : track (mark s)) (i : Nat) (I : i≤16) :
    let x := mark s i
    let d := tag s i
    (d=1 → x=16 ∨ x=33) ∧ (d=2 → x=15 ∨ x=32) ∧
    (14≤x ∧ x≤30 → (d=3 ↔ x=14)) ∧ (16≤x ∧ x≤32 → (d=3 ↔ x=31)) ∧
    (15≤x ∧ x≤31 → rank d=x) := by
  have a := Edges.limits X i I
  rw [← recover s i]
  exact small _ (by omega)

theorem shapes (s : Plan) (V : valid s) (H : high s) :
    (tag s 7=3 → tag s 8=1) ∧
    (tag s 8=3 → tag s 7≠1) ∧
    (tag s 7≠3 → rank (tag s 7)+2≤rank (tag s 8)) := by
  have x := path V H
  have l := Edges.limits x 7 (by decide)
  have u := Edges.limits x 8 (by decide)
  obtain ⟨a,_,c,_,r⟩ := properties x 7 (by decide)
  obtain ⟨_,_,_,e,f⟩ := properties x 8 (by decide)
  specialize c (by omega)
  specialize e (by omega)
  obtain ⟨i,I,Y⟩ := appears V 1 (by decide)
  obtain ⟨j,J,Z⟩ := appears V 2 (by decide)
  have one := (properties x i I).1 Y
  have two := (properties x j J).2.1 Z
  have B := x.2.1 7 8 (by decide) (by decide)
  have small8 : mark s 8≠32 := by
    have D := x.2.1 8 9 (by decide) (by decide)
    have L := Edges.limits x 9 (by decide)
    have N := x.2.2.1 0 9 (by decide) (by decide)
    rw [x.1] at N
    omega
  constructor
  · intro h
    have v := c.mp h
    have p := separated x 7 j (by decide) J
    have q := separated x j i J I
    have chosen : mark s i=16 := by omega
    have g : i=8 := by
      rcases Nat.lt_or_ge 7 i with h|h
      · have w := x.2.1 7 i (by omega) I
        omega
      · have w := x.2.1 i 7 h (by decide)
        omega
    exact g ▸ Y
  constructor
  · intro h h'
    have p := separated x j 7 J (by decide)
    have q := separated x 8 j (by decide) J
    have v := e.mp h
    have b := a h'
    omega
  · intro h
    rw [r (by omega),f (by omega)]
    omega

theorem detects {s : Plan} (V : valid s) (H : high s) : choose (tag s 7) (tag s 8)=true := by
  obtain ⟨a,b,c⟩ := shapes s V H
  unfold choose
  split
  · rename_i x;rw [a x];rfl
  split
  · rename_i _ y
    exact bne_iff_ne.mpr (b y)
  · apply decide_eq_true
    rename_i h _
    have e := c h
    omega

theorem asymmetric (a b : Nat) (Y : choose a b=true) : choose b a=false := by
  unfold choose at *
  by_cases x : a=3
  · subst a; simp at Y;subst b;rfl
  by_cases y : b=3
  · subst b; simp [x] at Y; simp [Y]
  simp [x,y] at Y ⊢
  omega

abbrev Rule := Nat → Nat → Bool
def decision (s : Plan) (t : Nat) (r : Rule) :=
  if r (tag s t) (tag s (t+1)) then swap s t else s
def works (t : Nat) (r : Rule) := ∀ s,valid s → accepts (decision s t r) 512
def onlyOne (t i : Nat) (r : Nat → Bool) :=
  ∀ s,valid s → accepts (if r (tag s i) then swap s t else s) 512

theorem fits {s : Plan} (V : valid s) : accepts s 512 ↔ ¬high s := by
  rw [optimum _ _ (allowed V),high]
  omega

theorem ready : works 7 choose := by
  intro s V
  have t : neighbor 7 := by unfold neighbor;decide
  unfold decision
  split
  · rename_i c
    have p := preserved t V
    apply (fits p).mpr
    intro bad
    have y := detects p bad
    have e := exchange s _ t
    change tag s 7=tag (swap s 7) 8 ∧ tag s 8=tag (swap s 7) 7 ∧ _ at e
    rw [←e.1,←e.2.1,asymmetric _ _ c] at y
    cases y
  · rename_i c
    exact (fits V).mpr (fun h => c (detects V h))

theorem twice (s : Plan) (t : Nat) : swap (swap s t) t=s := by
  funext i
  unfold swap
  rw [move_twice]

theorem forced {t : Nat} {r : Rule} {s : Plan} (W : works t r) (T : neighbor t)
    (V : valid s) (H : high s) : r (tag s t) (tag s (t+1))=true ∧ r (tag s (t+1)) (tag s t)=false := by
  have a := W s V
  have b := W _ (preserved T V)
  obtain ⟨e,f,_⟩ := exchange s t T
  unfold decision at a b
  rw [←e,←f,twice] at b
  constructor
  · split at a
    · assumption
    · exact False.elim ((fits V).mp a H)
  · cases c : r (tag s (t+1)) (tag s t) with
    | false => rfl
    | true =>
      rw [c,ite_eq_left rfl] at b
      exact False.elim ((fits V).mp b H)

def row (l : List Nat) : Plan := fun i => l[i-1]?.getD 0
def a31 := descending
def a15 := row [15,13,11,9,7,3,1,5,2,16,14,12,10,8,6,4]
def a53 := row [2,15,13,11,9,7,5,3,1,16,14,12,10,8,6,4]
def a14 := row [15,13,11,9,7,5,3,1,4,2,16,14,12,10,8,6]
def a41 := row [14,12,10,8,6,2,16,4,1,15,13,11,9,7,5,3]
def sample (s : Plan) := valid s ∧ high s

theorem samples : sample a31 ∧ sample a15 ∧ sample a53 ∧ sample a14 ∧ sample a41 := by
  unfold sample high
  refine ⟨⟨checked ?_,by decide +kernel⟩,⟨checked ?_,by decide +kernel⟩,
    ⟨checked ?_,by decide +kernel⟩,⟨checked ?_,by decide +kernel⟩,⟨checked ?_,by decide +kernel⟩⟩ <;>
    unfold check <;> decide +kernel

theorem cycle {r : Rule} (W : works 7 r) :
    r 3 1=true ∧ r 1 5=true ∧ r 5 3=true ∧ r 1 3=false ∧ r 5 1=false ∧ r 3 5=false := by
  have t : neighbor 7 := by unfold neighbor;decide
  obtain ⟨a,b,c,_⟩ := samples
  have p := forced W t a.1 a.2
  have q := forced W t b.1 b.2
  have z := forced W t c.1 c.2
  exact ⟨p.1,q.1,z.1,p.2,q.2,z.2⟩

theorem unique (t : Nat) (T : neighbor t) : (∃ r, works t r) ↔ t=7 := by
  constructor
  · rintro ⟨r,W⟩
    have R : reliable t := by
      intro s v h
      have e := forced W T v h
      have g := W s v
      rwa [decision,ite_eq_left e.1] at g
    rcases (central t T).mp R with h|h
    · exact h
    · subst t
      obtain ⟨_,_,_,u,v⟩ := samples
      have a : r 1 4=true := (forced W T u.1 u.2).1
      have b : r 1 4=false := (forced W T v.1 v.2).2
      rw [a] at b
      cases b
  · rintro rfl
    exact ⟨choose,ready⟩

theorem not_single (i : Nat) (r : Nat → Bool) : ¬ onlyOne 7 i r := by
  intro W
  by_cases l : i=7
  · subst i
    obtain ⟨a,_,_,_,_,b⟩ := cycle (r:=fun x _ => r x) W
    rw [a] at b
    cases b
  by_cases h : i=8
  · subst i
    obtain ⟨a,_,_,_,b,_⟩ := cycle (r:=fun _ y => r y) W
    rw [a] at b
    cases b
  have T : neighbor 7 := by unfold neighbor;decide
  have x := samples.1
  have a := W _ x.1
  have b := W _ (preserved T x.1)
  rw [swapped _ _ _ T,move,ite_eq_right l,ite_eq_right h,twice] at b
  split at a
  · rename_i e
    rw [ite_eq_left e] at b
    exact (fits x.1).mp b x.2
  · exact (fits x.1).mp a x.2

end LocalRule
