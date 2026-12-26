import RunNames

/-! Snapshots of a two-use register. Each stored bit may be old or new.
    Only the three valid cell codes are inputs to the lamp test. -/
namespace Lamp
open RunNames

inductive Stage where
  | fresh | once | spent
open Stage
abbrev Tape := List Stage
abbrev Rule := Tape → Bool
def allTape (p : Tape → Prop) := ∀ xs, p xs
def allStage (p : Stage → Prop) := ∀ x, p x
def allRule (p : Rule → Prop) := ∀ code, p code
def either (p q : Prop) := p ∨ q
def eqS (x y : Stage) := x = y
def size (xs : Tape) := xs.length
def zeros (n : Nat) := List.replicate n fresh
def atCell (p : Tape) (x : Stage) (s : Tape) : Tape := p ++ x :: s
def pairOf (x : Stage) : Tape := [x,x]
def flipB (x y : Bool) := x ^^ y
def oldBit : Stage → Bool
  | once => true
  | _ => false
def spentBit : Stage → Bool
  | spent => true
  | _ => false
def foldBits (f : Stage → Bool) : Rule
  | [] => false
  | x::xs => flipB (f x) (foldBits f xs)

def Pick : Bool → Bool → Bool → Prop :=
fun a b c => either (eqB c a) (eqB c b)

def Mix : Stage → Stage → Stage → Prop :=
fun x y z => both (Pick (oldBit x) (oldBit y) (oldBit z))
                  (Pick (spentBit x) (spentBit y) (spentBit z))

def Endpoint : Stage → Stage → Stage → Prop :=
fun x y z => either (eqS z x) (eqS z y)

def CornerLaw : Prop :=
allStage (fun x => allStage (fun y => allStage (fun z =>
  iffP (both (Mix x y z) (deny (Endpoint x y z)))
    (both (eqS z fresh) (either (both (eqS x once) (eqS y spent))
                                 (both (eqS x spent) (eqS y once)))))))

def InDesk : Nat → Tape → Tape → Prop :=
fun n p s => eqN (size (atCell p fresh s)) n

def Protected : Nat → Rule → Prop :=
fun n code => allTape (fun p => allTape (fun s => implies (InDesk n p s)
  (allStage (fun x => allStage (fun y => allStage (fun z =>
    implies (Mix x y z) (implies (Pick (code (atCell p x s)) (code (atCell p y s))
      (code (atCell p z s))) (Endpoint x y z))))))))

def Toggle : Nat → Rule → Prop :=
fun n code => allTape (fun p => allTape (fun s => implies (InDesk n p s)
  (both (eqB (code (atCell p once s)) (notB (code (atCell p fresh s))))
        (eqB (code (atCell p spent s)) (notB (code (atCell p fresh s)))))))

def LocalLaw : Prop :=
allN (fun n => allRule (fun code => iffP (Protected n code) (Toggle n code)))

def Used : Stage → Bool :=
fun x => orB (oldBit x) (spentBit x)

def Light : Rule :=
foldBits Used

def Visits : Rule :=
foldBits oldBit

def ParityLaw : Prop :=
allN (fun n => Protected n Light)

def ClassLaw : Prop :=
allN (fun n => allRule (fun code => iffP (Protected n code)
  (allTape (fun xs => implies (eqN (size xs) n)
    (eqB (code xs) (flipB (Light xs) (code (zeros n))))))))

def FlatLaw : Prop :=
allN (fun n => allB (fun b => iffP (Protected n (fun _ => b)) (eqN n zero)))

def VisitsLaw : Prop :=
allN (fun n => iffP (Protected n Visits) (eqN n zero))

def SimultaneousLaw : Prop :=
allRule (fun code => implies (Protected two code)
  (both (both (Mix once spent fresh) (deny (Endpoint once spent fresh)))
    (both (eqB (code (pairOf fresh)) (code (pairOf once)))
          (eqB (code (pairOf fresh)) (code (pairOf spent))))))

def SecondOnly : Nat → Rule → Prop :=
fun n code => allTape (fun p => allTape (fun s => implies (InDesk n p s)
  (allStage (fun z => implies (Mix once spent z)
    (implies (Pick (code (atCell p once s)) (code (atCell p spent s))
                   (code (atCell p z s))) (Endpoint once spent z))))))

def ForwardLaw : Prop :=
allN (fun n => allRule (fun code => iffP (Protected n code) (SecondOnly n code)))

def Twins : Tape → Tape → Tape → Stage → Tape :=
fun p m s x => atCell p x (atCell m x s)

def AnywhereLaw : Prop :=
allRule (fun code => allTape (fun p => allTape (fun m => allTape (fun s =>
  implies (Protected (size (Twins p m s fresh)) code)
    (both (eqB (code (Twins p m s fresh)) (code (Twins p m s once)))
          (eqB (code (Twins p m s fresh)) (code (Twins p m s spent))))))))

theorem corner_law : CornerLaw := by
  intro x y z
  cases x <;> cases y <;> cases z <;>
    simp [Endpoint, Mix, Pick, both, either, eqB, eqS, deny, iffP, oldBit, spentBit]

private theorem other (x y : Bool) (h : x ≠ y) : y = notB x := by
  cases x <;> cases y <;> first | rfl | exact (h rfl).elim

private theorem toggle_if {n : Nat} {f : Rule} (h : SecondOnly n f) : Toggle n f := by
  intro p s len
  have no : ¬ Pick (f (atCell p once s)) (f (atCell p spent s))
      (f (atCell p fresh s)) := by
    intro e
    have k := h p s len fresh ⟨.inr rfl, .inl rfl⟩ e
    rcases k with k | k <;> cases k
  exact ⟨other _ _ (fun e => no (.inl e)),other _ _ (fun e => no (.inr e))⟩

theorem local_law : LocalLaw := by
  intro n f
  constructor
  · exact fun h => toggle_if (fun p s len => h p s len once spent)
  · intro h p s len x y z mix e
    by_cases ok : Endpoint x y z
    · exact ok
    obtain ⟨ez,r⟩ := (corner_law x y z).mp ⟨mix,ok⟩
    obtain ⟨a,b⟩ := h p s len
    unfold eqB at a b
    rcases r with ⟨ex,ey⟩ | ⟨ex,ey⟩ <;>
      unfold eqS at ex ey ez <;>
      simp [Pick, either, eqB, ex, ey, ez, a, b, notB] at e

private theorem light_split (p : Tape) (x : Stage) (s : Tape) :
    Light (atCell p x s) = flipB (Light p) (flipB (Used x) (Light s)) := by
  unfold Light atCell
  induction p with
  | nil => simp [foldBits, flipB]
  | cons y tail ih =>
    simp only [List.cons_append, foldBits, ih]
    generalize Used y = a
    generalize foldBits Used tail = b
    generalize flipB (Used x) (foldBits Used s) = c
    cases a <;> cases b <;> cases c <;> rfl

theorem parity_law : ParityLaw := by
  intro n
  apply (local_law n Light).mpr
  intro p s _
  unfold both eqB
  simp only [light_split]
  cases Light p <;> cases Light s <;> exact ⟨rfl,rfl⟩

private theorem fixed (n : Nat) (f : Rule) (h : Toggle n f)
    (p s : Tape) (x : Stage) (len : InDesk n p s) :
    flipB (Light (atCell p x s)) (f (atCell p x s)) =
    flipB (Light (atCell p fresh s)) (f (atCell p fresh s)) := by
  obtain ⟨a,b⟩ := h p s len
  obtain ⟨c,d⟩ := (local_law n Light).mp (parity_law n) p s len
  unfold eqB at a b c d
  cases x
  · rfl
  · rw [a,c]
    cases Light (atCell p fresh s) <;> cases f (atCell p fresh s) <;> rfl
  · rw [b,d]
    cases Light (atCell p fresh s) <;> cases f (atCell p fresh s) <;> rfl

private theorem normalize (n : Nat) (f : Rule) (h : Toggle n f)
    (p s : Tape) (len : (p ++ s).length = n) :
    flipB (Light (p ++ s)) (f (p ++ s)) =
    flipB (Light (p ++ zeros s.length)) (f (p ++ zeros s.length)) := by
  induction s generalizing p with
  | nil => rfl
  | cons x s ih =>
    have L : InDesk n p s := by simpa [InDesk, eqN, atCell, size] using len
    refine (fixed n f h p s x L).trans ?_
    have E := ih (p ++ [fresh]) (by simpa [List.append_assoc] using len)
    simpa [zeros, atCell,List.replicate_succ] using E

private theorem baseline (n : Nat) : Light (zeros n) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold zeros Light at *
    rw [List.replicate_succ,foldBits,ih]
    rfl

theorem class_law : ClassLaw := by
  intro n f
  refine Iff.trans (local_law n f) ?_
  constructor
  · intro h xs len
    change xs.length = n at len
    have e := normalize n f h [] xs (by simpa using len)
    simp only [List.nil_append,len,baseline] at e
    unfold eqB
    cases a : Light xs <;> cases b : f xs <;> cases c : f (zeros n) <;>
      rw [a,b,c] at e <;> first | rfl | cases e
  · intro h p s len
    have H (x : Stage) : f (atCell p x s) =
        flipB (Light (atCell p x s)) (f (zeros n)) :=
      h _ (by simpa [InDesk, size, eqN, atCell] using len)
    obtain ⟨a,b⟩ := (local_law n Light).mp (parity_law n) p s len
    unfold eqB at a b
    unfold both eqB
    simp only [H,a,b]
    cases Light (atCell p fresh s) <;> cases f (zeros n) <;> exact ⟨rfl,rfl⟩

private theorem noKeys (f : Rule) : Protected 0 f := by
  intro p s len
  simp [InDesk, size, atCell, eqN] at len

theorem flat_law : FlatLaw := by
  intro n b
  cases n with
  | zero => exact ⟨fun _ => rfl,fun _ => noKeys _⟩
  | succ n =>
    constructor
    · intro h
      have e := ((local_law _ _).mp h [] (zeros n)
        (by simp [InDesk,size,atCell,eqN,zeros])).1
      cases b <;> cases e
    · intro h
      cases h

private theorem visits_blank (n : Nat) : Visits (zeros n) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold zeros Visits at *
    rw [List.replicate_succ,foldBits,ih]
    rfl

theorem visits_law : VisitsLaw := by
  intro n
  cases n with
  | zero => exact ⟨fun _ => rfl,fun _ => noKeys _⟩
  | succ n =>
    constructor
    · intro h
      have e := ((local_law _ _).mp h [] (zeros n)
        (by simp [InDesk,size,atCell,eqN,zeros])).2
      change flipB false (Visits (zeros n)) = notB (flipB false (Visits (zeros n))) at e
      rw [visits_blank] at e
      cases e
    · intro h
      cases h

theorem simultaneous_law : SimultaneousLaw := by
  intro code h
  have e (x : Stage) : code (pairOf x) = flipB (Light (pairOf x)) (code (zeros two)) :=
    (class_law _ _).mp h (pairOf x) rfl
  refine ⟨⟨⟨.inr rfl,.inl rfl⟩, ?_⟩, ?_, ?_⟩
  · simp [Endpoint,eqS,either,deny]
  · exact (e fresh).trans (e once).symm
  · exact (e fresh).trans (e spent).symm

theorem forward_law : ForwardLaw := by
  intro n f
  constructor
  · exact fun h p s len => h p s len once spent
  · intro h
    apply (local_law n f).mpr
    exact toggle_if h

theorem anywhere_law : AnywhereLaw := by
  intro f p m s h
  have e (x : Stage) : f (Twins p m s x) = flipB (Light (Twins p m s x))
      (f (zeros (size (Twins p m s fresh)))) :=
    (class_law _ _).mp h _ (by simp [eqN,size,Twins,atCell])
  unfold both eqB
  simp only [e]
  simp only [Twins,light_split]
  cases Light p <;> cases Light m <;> cases Light s <;> exact ⟨rfl,rfl⟩

end Lamp
