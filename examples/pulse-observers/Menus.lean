import FixedList

/- Two alternative fixed menus. One distinguishes all four skip patterns.
   The other gives up the distinction between skipping 16 alone and
   skipping both in order to keep the expensive source comparison. -/
noncomputable section
namespace Menus
open ProbeTree Branching FixedList Five Skip ExamplePrice

def index : Cell → ℕ
  | .fifteen => 0
  | .big => 1
  | .small => 2
  | .sixteen => 3
  | .both => 4

theorem all_tests {x : ℝ} {c : Cell} (h : region c x) :
    (bit first x = decide (0 < index c) ∧ clear first x) ∧
    (bit fine x = decide (1 < index c) ∧ clear fine x) ∧
    (bit middle x = decide (2 < index c) ∧ clear middle x) ∧
    (bit last x = decide (3 < index c) ∧ clear last x) := by
  cases c with
  | fifteen =>
    unfold region at h
    obtain ⟨a0,b0⟩ := left_test (p:=first) h.2 (by norm_num [first]) (by norm_num [first,noise,kB])
    obtain ⟨a1,b1⟩ := left_test (p:=fine) h.2 (by norm_num [fine]) (by norm_num [fine,noise,kB])
    obtain ⟨a2,b2⟩ := left_test (p:=middle) h.2 (by norm_num [middle]) (by norm_num [middle,noise,kB])
    obtain ⟨a3,b3⟩ := left_test (p:=last) h.2 (by norm_num [last]) (by norm_num [last,noise,kB])
    exact ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩,a3,b3⟩
  | big =>
    unfold region at h
    obtain ⟨a0,b0⟩ := right_test (p:=first) h.1 (by norm_num [first]) (by norm_num [first,noise,kB])
    obtain ⟨a1,b1⟩ := left_test (p:=fine) h.2 (by norm_num [fine]) (by norm_num [fine,noise,kB])
    obtain ⟨a2,b2⟩ := left_test (p:=middle) h.2 (by norm_num [middle]) (by norm_num [middle,noise,kB])
    obtain ⟨a3,b3⟩ := left_test (p:=last) h.2 (by norm_num [last]) (by norm_num [last,noise,kB])
    exact ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩,a3,b3⟩
  | small =>
    unfold region at h
    obtain ⟨a0,b0⟩ := right_test (p:=first) h.1 (by norm_num [first]) (by norm_num [first,noise,kB])
    obtain ⟨a1,b1⟩ := right_test (p:=fine) h.1 (by norm_num [fine]) (by norm_num [fine,noise,kB])
    obtain ⟨a2,b2⟩ := left_test (p:=middle) h.2 (by norm_num [middle]) (by norm_num [middle,noise,kB])
    obtain ⟨a3,b3⟩ := left_test (p:=last) h.2 (by norm_num [last]) (by norm_num [last,noise,kB])
    exact ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩,a3,b3⟩
  | sixteen =>
    unfold region at h
    obtain ⟨a0,b0⟩ := right_test (p:=first) h.1 (by norm_num [first]) (by norm_num [first,noise,kB])
    obtain ⟨a1,b1⟩ := right_test (p:=fine) h.1 (by norm_num [fine]) (by norm_num [fine,noise,kB])
    obtain ⟨a2,b2⟩ := right_test (p:=middle) h.1 (by norm_num [middle]) (by norm_num [middle,noise,kB])
    obtain ⟨a3,b3⟩ := left_test (p:=last) h.2 (by norm_num [last]) (by norm_num [last,noise,kB])
    exact ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩,a3,b3⟩
  | both =>
    unfold region at h
    obtain ⟨a0,b0⟩ := right_test (p:=first) h.1 (by norm_num [first]) (by norm_num [first,noise,kB])
    obtain ⟨a1,b1⟩ := right_test (p:=fine) h.1 (by norm_num [fine]) (by norm_num [fine,noise,kB])
    obtain ⟨a2,b2⟩ := right_test (p:=middle) h.1 (by norm_num [middle]) (by norm_num [middle,noise,kB])
    obtain ⟨a3,b3⟩ := right_test (p:=last) h.1 (by norm_num [last]) (by norm_num [last,noise,kB])
    exact ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩,a3,b3⟩

def maskMenu : List Test := [first,middle,last]
def sourceMenu : List Test := [first,fine,middle]
def allMenu : List Test := [first,fine,middle,last]

def fromMask : List Bool → Cell
  | false :: _ => .fifteen
  | _ :: false :: _ => .big
  | _ :: _ :: false :: _ => .sixteen
  | _ => .both

def fromSource : List Bool → Cell
  | false :: _ => .fifteen
  | _ :: false :: _ => .big
  | _ :: _ :: false :: _ => .small
  | _ => .sixteen

def fromAll : List Bool → Cell
  | false :: _ => .fifteen
  | _ :: false :: _ => .big
  | _ :: _ :: false :: _ => .small
  | _ :: _ :: _ :: false :: _ => .sixteen
  | _ => .both

theorem rows {x : ℝ} {c : Cell} (h : region c x) :
    FixedList.valid maskMenu x ∧ FixedList.valid sourceMenu x ∧ FixedList.valid allMenu x ∧
    fromMask (bits maskMenu x) = (if c = .small then Cell.big else c) ∧
    fromSource (bits sourceMenu x) = (if c = .both then Cell.sixteen else c) ∧
    fromAll (bits allMenu x) = c := by
  obtain ⟨⟨a,b⟩,⟨d,e⟩,⟨f,g⟩,j,k⟩ := all_tests h
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    simp [maskMenu] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  · intro p hp
    simp [sourceMenu] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  · intro p hp
    simp [allMenu] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  simp only [bits,maskMenu,sourceMenu,allMenu,List.map_cons,a,d,f,j]
  cases c <;> exact ⟨rfl,rfl,rfl⟩

theorem prices :
    total maskMenu = 0.050084 ∧ total sourceMenu = 0.625084 ∧ total allMenu = 0.675084 := by
  norm_num [total,maskMenu,sourceMenu,allMenu,first,fine,middle,last]

theorem unbudgeted : resolves cell allMenu fromAll := by
  intro m j x h
  obtain ⟨_,_,v,_,_,r⟩ := rows (within h)
  exact ⟨v,r⟩

variable {α : Type}
def possible (q : Mask → Bool → α) := ∃ ps f, checks q ps f

theorem masks {q : Mask → Bool → α} (e : stable q)
    (h : q normal true = q normal false) : possible q := by
  refine ⟨maskMenu,fun l => decode q (fromMask l),?_⟩
  intro m j x run
  obtain ⟨v,_,_,r,_,_⟩ := rows (within run)
  refine ⟨v,by linarith only [prices.1,bank_floor m],?_⟩
  change decode q (fromMask (bits maskMenu x)) = q m j
  rw [r]
  have rewrite (c : Cell) : decode q (if c = .small then Cell.big else c) = decode q c := by
    cases c <;> first | rfl | exact h
  rw [rewrite,collapse e]

theorem sources {q : Mask → Bool → α} (e : stable q)
    (h : q only16 true = q Skip.both true) : possible q := by
  refine ⟨sourceMenu,fun l => decode q (fromSource l),?_⟩
  intro m j x run
  obtain ⟨_,v,_,_,r,_⟩ := rows (within run)
  refine ⟨v,by linarith only [prices.2.1,bank_floor m],?_⟩
  change decode q (fromSource (bits sourceMenu x)) = q m j
  rw [r]
  have u := e only16 (by simp [normal,only16])
  have w := e Skip.both (by simp [normal,Skip.both])
  have eq := u.trans (h.trans w.symm)
  have rewrite (c : Cell) : decode q (if c = .both then Cell.sixteen else c) = decode q c := by
    cases c <;> first | rfl | exact eq
  rw [rewrite,collapse e]

theorem classification (q : Mask → Bool → α) :
    possible q ↔ stable q ∧
      (q normal true = q normal false ∨ q only16 true = q Skip.both true) := by
  constructor
  · rintro ⟨ps,f,h⟩
    exact ⟨necessary (adapt h),restriction h⟩
  · rintro ⟨e,h|h⟩
    · exact masks e h
    · exact sources e h

theorem strict_gain :
    (∃ t, certified cell t) ∧ ¬ possible cell := by
  refine ⟨⟨reader,Branching.valid⟩,?_⟩
  rw [classification]
  simp [cell,normal,only16,Skip.both]

end Menus
