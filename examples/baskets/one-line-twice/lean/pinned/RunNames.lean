import TwoReadings

namespace RunNames

def zero := 0
def one := 1
def two := 2
def three := 3
def four := 4
def five := 5
def seventeen := 17
def off := false
def lit := true
def eqN (i j : Nat) := i = j
def neN (i j : Nat) := i ≠ j
def ltN (i j : Nat) := i < j
def leN (i j : Nat) := i ≤ j
def sameN (i j : Nat) := decide (i = j)
def power (b : Nat) := 2 ^ b
def eqB (a b : Bool) := a = b
def notB (a : Bool) := !a
def andB (a b : Bool) := a && b
def orB (a b : Bool) := a || b
def choose (a : Bool) := fun (x y : Nat) => if a then x else y
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def deny (p : Prop) := ¬ p
def implies (p q : Prop) := p → q
def allB (p : Bool → Prop) := ∀ b, p b
def allN (p : Nat → Prop) := ∀ i, p i
def allMap (p : (Nat → Nat) → Prop) := ∀ f, p f
def someMap (p : (Nat → Nat) → Prop) := ∃ f, p f
def allSide (p : (Bool → Nat) → Prop) := ∀ f, p f
def someSide (p : (Bool → Nat) → Prop) := ∃ f, p f
def someRead (p : (Nat → Bool) → Prop) := ∃ f, p f
def someCompare (p : (Nat → Nat → Bool) → Prop) := ∃ f, p f
def someJoin (p : (Nat → Nat → Nat) → Prop) := ∃ f, p f
def six := 6
def sixtyFour := 64
def successor (i : Nat) := i + 1
def addN (i j : Nat) := i + j

def SideReads : (Bool → Nat) → Prop :=
fun code =>
  someRead (fun read => allB (fun reused => eqB (read (code reused)) reused))

def PairLaw : Prop :=
allSide (fun code =>
  iffP (SideReads code) (neN (code off) (code lit)))

def PairCostLaw : Prop :=
allN (fun count =>
  iffP (someSide (fun code => both (allB (fun b => ltN (code b) count))
    (SideReads code))) (leN two count))

def CopyLaw : Prop :=
allSide (fun code => allMap (fun post =>
  implies (eqN (code off) (code lit))
    (deny (SideReads (fun reused => post (code reused))))))

def Separate : Nat → (Nat → Nat) → Prop :=
fun n tag =>
  allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n)
      (implies (eqN (tag i) (tag j)) (eqN i j)))))

def Fits : Nat → Nat → (Nat → Nat) → Prop :=
fun n slots tag => allN (fun i => implies (ltN i n) (ltN (tag i) slots))

def Exact : Nat → (Nat → Nat) → Prop :=
fun n tag =>
  someCompare (fun compare => allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n)
      (eqB (compare (tag i) (tag j)) (sameN i j))))))

def CanLabel : Nat → Nat → Prop :=
fun n slots => someMap (fun tag => both (Fits n slots tag) (Exact n tag))

def LabelLaw : Prop :=
allN (fun n => allMap (fun tag => iffP (Exact n tag) (Separate n tag)))

def CapacityLaw : Prop :=
allN (fun n => allN (fun slots =>
  iffP (CanLabel n slots) (leN n slots)))

def BitsLaw : Prop :=
allN (fun n => allN (fun b =>
  iffP (CanLabel n (power b)) (leN n (power b))))

def SeventeenLaw : Prop :=
both (CanLabel seventeen (power five)) (deny (CanLabel seventeen (power four)))

def StatusLaw : Prop :=
both (CanLabel three (power two)) (deny (CanLabel three (power one)))

def Original : Bool → Nat → Nat :=
fun agree trails => choose agree trails one

def Decide : Bool → Nat → Bool → Bool → Nat :=
fun agree trails reused apart =>
  choose (orB (notB agree) (sameN trails one)) one
    (choose reused (choose apart zero one)
      (choose (andB apart (sameN trails two)) two zero))

def CountLaw : Prop :=
allB (fun agree => allN (fun trails => allB (fun reused => allB (fun apart =>
  iffP (eqN (Decide agree trails reused apart) two)
    (both (eqN (Original agree trails) two)
          (both (eqB reused off) (eqB apart lit)))))))

def ReuseLaw : Prop :=
allB (fun agree => allN (fun trails =>
  eqN (Decide agree trails lit off) one))

def OpenLaw : Prop :=
both (eqN (Decide lit two off off) zero)
  (eqN (Decide lit two lit lit) zero)

def BoundLaw : Prop :=
allB (fun actual => allB (fun reused => allB (fun apart =>
  implies (implies (eqB reused lit) (eqB actual lit))
    (implies (implies (eqB apart lit) (eqB actual off))
      (both (implies (eqN (Decide lit two reused apart) one) (eqB actual lit))
            (implies (eqN (Decide lit two reused apart) two) (eqB actual off)))))))

def FalseSplitLaw : Prop :=
both (eqN (Original lit two) two)
  (both (eqN (Decide lit two lit off) one) (eqN (Decide lit two off lit) two))

def NoSplit : (Nat → Nat) → (Nat → Nat) → Prop :=
fun run tag =>
  allN (fun i => allN (fun j => implies (eqN (run i) (run j)) (eqN (tag i) (tag j))))

def Faithful : (Nat → Nat) → (Nat → Nat) → Prop :=
fun run tag =>
  allN (fun i => allN (fun j => iffP (eqN (run i) (run j)) (eqN (tag i) (tag j))))

def EvidenceLaw : Prop :=
allMap (fun run => allMap (fun tag =>
  iffP (Faithful run tag) (both (NoSplit run tag) (NoSplit tag run))))

def CatchLaw : Prop :=
allMap (fun run => allMap (fun tag =>
  iffP (NoSplit run tag)
    (allN (fun i => allN (fun j =>
      implies (eqN (run i) (run j)) (eqB (sameN (tag i) (tag j)) lit))))))

def AlwaysLaw : Prop :=
both (NoSplit (fun i => i) (fun _i => zero))
  (deny (Faithful (fun i => i) (fun _i => zero)))

def AliasLaw : Prop :=
both (Faithful (fun _i => zero) (fun _i => zero))
  (both (eqB (sameN zero one) off)
    (deny (NoSplit (fun _i => zero) (fun i => i))))

def SideExampleLaw : Prop :=
both (SideReads (fun reused => choose reused one zero))
  (deny (SideReads (fun _b => zero)))

def NoMerge : Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun n run tag =>
  allN (fun i => allN (fun j => implies (ltN i n) (implies (ltN j n)
    (implies (eqN (tag i) (tag j)) (eqN (run i) (run j))))))

def Recover : Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun n run tag =>
  someMap (fun f => allN (fun i => implies (ltN i n) (eqN (f (tag i)) (run i))))

def Recognize : Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun n run tag =>
  someCompare (fun read => allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n)
      (eqB (read (tag i) (tag j)) (sameN (run i) (run j)))))))

def RecoverLaw : Prop :=
allN (fun n => allMap (fun run => allMap (fun tag =>
  iffP (Recover n run tag) (NoMerge n run tag))))

def RecognizeLaw : Prop :=
allN (fun n => allMap (fun run => allMap (fun tag =>
  iffP (Recognize n run tag) (NoMerge n run tag))))

def Refines : Nat → (Nat → Nat) → (Nat → Nat) → (Nat → Nat) → Prop :=
fun n truth seen extra =>
  allN (fun i => allN (fun j => implies (ltN i n) (implies (ltN j n)
    (implies (eqN (seen i) (seen j))
      (implies (eqN (extra i) (extra j)) (eqN (truth i) (truth j)))))))

def Solves : Nat → (Nat → Nat) → (Nat → Nat) → (Nat → Nat) → Prop :=
fun n truth seen extra =>
  someJoin (fun read => allN (fun i => implies (ltN i n)
    (eqN (read (seen i) (extra i)) (truth i))))

def RefinementLaw : Prop :=
allN (fun n => allMap (fun truth => allMap (fun seen => allMap (fun extra =>
  iffP (Solves n truth seen extra) (Refines n truth seen extra)))))

def BinaryLaw : Prop :=
allN (fun n => allMap (fun truth => allMap (fun seen =>
  implies (Fits n two truth)
    (both (iffP (Solves n truth seen (fun _i => zero)) (NoMerge n truth seen))
          (someMap (fun e => both (Fits n two e) (Solves n truth seen e)))))))

def RadixLaw : Prop :=
both (eqN (power zero) one)
  (allN (fun b => eqN (power (successor b)) (addN (power b) (power b))))

def SixLaw : Prop :=
eqN (power six) sixtyFour

theorem pair_law : PairLaw := by
  intro code
  constructor
  · rintro ⟨read,h⟩ e
    have f : code false = code true := e
    have a : read (code false) = false := h false
    have b : read (code true) = true := h true
    rw [f,b] at a
    contradiction
  · intro ne
    change code false ≠ code true at ne
    refine ⟨fun t => decide (t = code true), ?_⟩
    intro b
    cases b <;> simp [eqB,ne]

theorem pair_cost_law : PairCostLaw := by
  intro count
  constructor
  · rintro ⟨f,h,k⟩
    have ne : f false ≠ f true := (pair_law f).mp k
    have left : f false < count := h false
    have right : f true < count := h true
    change 2 ≤ count
    omega
  · intro h
    change 2 ≤ count at h
    refine ⟨fun b => if b then 1 else 0,?_,?_⟩
    · intro b
      unfold ltN
      cases b <;> simp <;> omega
    · exact (pair_law _).mpr (by intro bad; contradiction)

theorem copy_law : CopyLaw := by
  intro code post eq h
  exact (pair_law _ |>.mp h) (congrArg post eq)

theorem label_law : LabelLaw := by
  intro n tag
  constructor
  · rintro ⟨read,h⟩ i j hi hj same
    have a := h i i hi hi
    have b := h i j hi hj
    unfold eqN at same
    simp only [eqB,sameN] at a b
    rw [← same,a] at b
    unfold eqN
    exact of_decide_eq_true b.symm
  · intro inj
    refine ⟨sameN,?_⟩
    intro i j hi hj
    have f : tag i = tag j ↔ i = j :=
      ⟨fun h => inj i j hi hj h, congrArg tag⟩
    unfold sameN eqB
    simp only [f]

theorem capacity_law : CapacityLaw := by
  intro n slots
  constructor
  · rintro ⟨tag,fits,h⟩
    have sep := (label_law _ _).mp h
    let send : Fin n → Fin slots := fun i => ⟨tag i.val,fits i.val i.isLt⟩
    have inj : Function.Injective send := by
      intro i j eq
      exact Fin.ext (sep _ _ i.isLt j.isLt (congrArg Fin.val eq))
    have distinct : ((List.finRange n).map send).Nodup :=
      List.pairwise_map.mpr ((List.nodup_finRange _).imp inj.ne)
    have sub : (List.finRange n).map send ⊆ List.finRange slots :=
      fun i _ => List.mem_finRange i
    unfold leN
    simpa using distinct.length_le_of_subset sub
  · intro h
    exact ⟨id,fun _ hi => Nat.lt_of_lt_of_le hi h,
      (label_law _ _).mpr (fun _ _ _ _ e => e)⟩

theorem bits_law : BitsLaw := by
  exact fun n b => capacity_law n (power b)

theorem seventeen_law : SeventeenLaw := by
  exact ⟨(bits_law _ _).mpr (show 17 ≤ 2^5 by decide),
    fun h => (show ¬17 ≤ 2^4 by decide) ((bits_law _ _).mp h)⟩

theorem status_law : StatusLaw := by
  exact ⟨(bits_law _ _).mpr (show 3 ≤ 2^2 by decide),
    fun h => (show ¬3 ≤ 2^1 by decide) ((bits_law _ _).mp h)⟩

theorem count_law : CountLaw := by
  intro agree trails reused apart
  by_cases e : trails = 1 <;> by_cases f : trails = 2 <;>
    cases agree <;> cases reused <;> cases apart <;>
    simp [Decide,Original,notB,orB,sameN,one,two,zero,choose,andB,
      eqN,eqB,off,lit,iffP,both,e,f] <;> omega

theorem reuse_law : ReuseLaw := by
  intro agree trails
  unfold eqN Decide choose lit off
  split <;> rfl

theorem open_law : OpenLaw := by
  exact ⟨rfl,rfl⟩

theorem bound_law : BoundLaw := by
  intro actual reused apart
  unfold implies eqB both eqN
  cases actual <;> cases reused <;> cases apart <;>
    decide +revert

theorem false_split_law : FalseSplitLaw := by
  exact ⟨rfl,rfl,rfl⟩

/-- Reuse of #001's previous distinctions. -/
def originalCode : TwoReadings.Origin → Nat
  | .distinct => 2
  | .shared => 1
  | .unresolved => 0

def resultCode : TwoReadings.Result → Nat
  | .yes => 2
  | .no => 1
  | .unresolved => 0

theorem prior_rule (b : Bool) (o : TwoReadings.Origin) :
    Original b (originalCode o) = resultCode (TwoReadings.second b o) := by
  cases b <;> cases o <;> rfl

theorem keep_the_old_no (o : TwoReadings.Origin) (b r a : Bool)
    (h : TwoReadings.second b o = .no) :
    Decide b (originalCode o) r a = 1 := by
  cases b <;> cases o <;> first | rfl | contradiction

theorem no_gain_from_matching_views {I O : Type} (t : TwoReadings.Test I O)
    (f g : I → O) (h : ∀ i, f i = g i) :
    ¬ ∃ read : List O → Bool, read (TwoReadings.transcript t f) = true ∧
      read (TwoReadings.transcript t g) = false :=
  TwoReadings.hidden_source t f g h

theorem evidence_law : EvidenceLaw := by
  intro run tag
  constructor
  · intro e
    exact ⟨fun i j => (e i j).mp,fun i j => (e i j).mpr⟩
  · rintro ⟨a,b⟩ i j
    exact ⟨a i j,b i j⟩

theorem catch_law : CatchLaw := by
  intro run tag
  constructor
  · intro h i j eq
    exact decide_eq_true (show tag i = tag j from h i j eq)
  · intro h i j eq
    unfold eqN
    exact of_decide_eq_true (h i j eq)

theorem always_law : AlwaysLaw := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro h
  have bad : 0 = 1 := (h 0 1).mpr rfl
  contradiction

theorem alias_law : AliasLaw := by
  refine ⟨fun _ _ => Iff.rfl,rfl,?_⟩
  intro h
  have bad : 0 = 1 := h 0 1 rfl
  contradiction

theorem side_example_law : SideExampleLaw := by
  refine ⟨(pair_law _).mpr ?_,?_⟩
  · intro h
    contradiction
  · exact fun h => (pair_law _).mp h rfl

/-- Finite worlds. The table is constructed one observation at a time. -/
theorem refinement_law : RefinementLaw := by
  intro n truth seen extra
  constructor
  · rintro ⟨read,h⟩ i j hi hj s e
    have a : read (seen i) (extra i) = truth i := h i hi
    have b : read (seen j) (extra j) = truth j := h j hj
    unfold eqN at s e ⊢
    rw [← a, ← b, s, e]
  · intro h
    induction n with
    | zero => exact ⟨fun _ _ => 0,fun i hi => by unfold ltN at hi; omega⟩
    | succ n ih =>
      obtain ⟨read,ok⟩ := ih (fun i j hi hj => h i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
      refine ⟨fun a b => if a = seen n ∧ b = extra n then truth n else read a b,?_⟩
      intro i hi
      change i < n+1 at hi
      change (if seen i = seen n ∧ extra i = extra n then truth n else read (seen i) (extra i)) = truth i
      split
      · rename_i eq
        exact h n i (Nat.lt_succ_self n) hi eq.1.symm eq.2.symm
      · rename_i ne
        have diff : i ≠ n := fun e => ne ⟨congrArg seen e,congrArg extra e⟩
        exact ok i (show i < n by omega)

theorem fixed_view (n : Nat) (truth seen : Nat → Nat) :
    Solves n truth seen (fun _ => zero) ↔ NoMerge n truth seen := by
  apply Iff.trans (refinement_law n truth seen (fun _ => zero))
  exact ⟨fun h i j hi hj e => h i j hi hj e rfl,fun h i j hi hj e _ => h i j hi hj e⟩

theorem binary_law : BinaryLaw := by
  intro n truth seen bit
  exact ⟨fixed_view n truth seen,truth,bit,fun _ e => e,fun _ _ => rfl⟩

theorem recover_law : RecoverLaw := by
  intro n run tag
  constructor
  · rintro ⟨read,h⟩
    exact (fixed_view n run tag).mp ⟨fun a _ => read a,h⟩
  · intro good
    obtain ⟨read,h⟩ := (fixed_view n run tag).mpr good
    exact ⟨fun a => read a zero,h⟩

theorem recognize_law : RecognizeLaw := by
  intro n run tag
  constructor
  · rintro ⟨read,h⟩ i j hi hj same
    have a := h i i hi hi
    have b := h i j hi hj
    unfold eqN at same ⊢
    simp only [eqB,sameN] at a b
    rw [← same,a] at b
    exact of_decide_eq_true b.symm
  · intro good
    obtain ⟨resolve,h⟩ := (recover_law n run tag).mpr good
    refine ⟨fun x y => sameN (resolve x) (resolve y),?_⟩
    intro i j hi hj
    have a : resolve (tag i) = run i := h i hi
    have b : resolve (tag j) = run j := h j hj
    change sameN (resolve (tag i)) (resolve (tag j)) = sameN (run i) (run j)
    rw [a,b]

/-- Pin the meaning of bit capacity against ordinary successor and addition. -/
theorem radix_law : RadixLaw := by
  refine ⟨rfl,?_⟩
  intro b
  unfold eqN power successor addN
  rw [Nat.pow_succ]
  omega

theorem six_law : SixLaw := by
  rfl

end RunNames
