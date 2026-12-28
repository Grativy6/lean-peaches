import Links
namespace Switch
open RunNames Retired Parcel
open Calendar (Quiet)
def flipIf (t b : Bool) := if t then !b else b
def Orient : Table → Seen → Table :=
fun f v i b => f i (flipIf (v i) b)

def Delta : Seen → Seen → Seen :=
fun v w i => agreesBit (v i) (w i)

def Good : Table → Seen → Prop :=
fun f v => aware reserve reserve fortyTwo (Orient f v)


def edges (f : Table) (p : Nat → Nat → Bool → Bool → Prop) :=
  ∀ i j, i<43 → j<43 → classes i≠classes j → ∀ b d, f i b=f j d → p i j b d
def consistentEdges (f : Table) (v : Seen) :=
  edges f (fun i j b d => flipIf (v i) b ≠ flipIf (v j) d)
def fixedEdges (f : Table) (d : Seen) :=
  edges f (fun i j _ _ => d i=d j)
def decided (f : Table) (n : Nat) (x y : Label) :=
  ∀ v w, Agreed n x y v w → (Good f v ↔ Good f w)

def ValuesLaw : Prop :=
allTable (fun f => allSeen (fun v => TwoValues f (Orient f v)))

def ConstraintLaw : Prop :=
allTable (fun f => allSeen (fun v =>
    iffP (Good f v) (consistentEdges f v)))

def RelativeLaw : Prop :=
allTable (fun f => allSeen (fun v => allSeen (fun w =>
    implies (Good f v) (iffP (Good f w) (fixedEdges f (Delta v w))))))

def ScopeLaw : Prop :=
allTable (fun f => allN (fun n => allMap (fun x => allMap (fun y =>
  allSeen (fun start => implies (Good f start)
    (iffP (decided f n x y) (allSeen (fun d => implies (Quiet n x y d) (fixedEdges f d)))))))))

def BlindLaw : Prop :=
allTable (fun f => allSeen (fun v =>
  iffP (common reserve reserve fortyTwo f)
       (common reserve reserve fortyTwo (Orient f v))))

theorem reverse_twice (v b : Bool) : flipIf v (flipIf v b)=b := by
  cases v <;> cases b <;> rfl

theorem values_law : ValuesLaw := by
  intro f v i _
  unfold eitherBits both eqN Orient
  cases v i
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem constraint_law : ConstraintLaw := by
  intro f v
  constructor
  · intro h i j l r ne b d hit same
    apply ne
    apply (sections _).mp h i j l r (flipIf (v i) b)
    unfold Orient
    rw [reverse_twice,hit,same,reverse_twice]
  · intro h
    apply (sections _).mpr
    intro i j l r b e
    by_cases z : classes i=classes j
    · exact z
    exact (h i j l r z (flipIf (v i) b) (flipIf (v j) b) e
      (by rw [reverse_twice,reverse_twice])).elim

theorem preservation (x y a b s t : Bool) (start : flipIf x s≠flipIf y t) :
    flipIf a s≠flipIf b t ↔ agreesBit x a=agreesBit y b := by
  cases x <;> cases y <;> cases a <;> cases b <;> cases s <;> cases t <;>
    first | decide | exact (start rfl).elim

theorem relative_law : RelativeLaw := by
  intro f v w ok
  have edge := (constraint_law f v).mp ok
  refine Iff.trans (constraint_law f w) ?_
  constructor
  · exact fun good i j l r z b d e =>
      (preservation _ _ _ _ _ _ (edge i j l r z b d e)).mp (good i j l r z b d e)
  · exact fun test i j l r z b d e =>
      (preservation _ _ _ _ _ _ (edge i j l r z b d e)).mpr (test i j l r z b d e)

theorem scope_law : ScopeLaw := by
  intro f n x y start ok
  constructor
  · intro exactTest d silent
    let w := fun i => if d i then start i else !start i
    have id (i : Nat) : agreesBit (start i) (w i)=d i := by
      unfold w;cases d i <;> cases start i <;> rfl
    have same : Agreed n x y start w := by
      intro k h
      apply (square _ _ _ _).mpr
      rw [id,id]
      exact silent k h
    have eq := (relative_law f start w ok).mp ((exactTest start w same).mp ok)
    intro i j l r bad b a e
    rw [←id i,←id j]
    exact eq i j l r bad b a e
  · intro test v w same
    have quiet : Quiet n x y (Delta v w) := fun k h => (square _ _ _ _).mp (same k h)
    have rev : Quiet n x y (Delta w v) :=
      fun k h => (square _ _ _ _).mp (Eq.symm (same k h))
    exact ⟨fun h => (relative_law f v w h).mpr (test _ quiet),
       fun h => (relative_law f w v h).mpr (test _ rev)⟩

theorem blind_law : BlindLaw := fun f v => invariance_law f _ (values_law f v)
end Switch
