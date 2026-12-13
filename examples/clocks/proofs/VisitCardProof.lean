import VisitCard
import CollatzMarks.Fifth.Earlier
import CleanPeaches.Translation.Permits

/-! Exact information on two nested sets of possible sources.
The optional prior is evidence of surviving a specified earlier sieve. -/
namespace VisitCardProof
open VisitCard CollatzMarks Fifth LocalFloor MovingCut CleanPeaches.Layer
open CleanPeaches.CorpusReceipt
variable {f : Bool} {q b n : ℕ}

def Valid (f : Bool) (n : ℕ) := n%12=5 ∧ Shape n ∧ (f=true → key n∈live)

abbrev Target (f : Bool) := {n : ℕ // Valid f n}

def reading (x : Target f) := (x.val%1594323, low x.val)
def bit (x : Target f) := fourthBit x.val
def blank (_ : Target f) := ()

def atFive (n : ℕ) := By n 5 ∧ ¬By n 4
def atSix (n : ℕ) := By n 6 ∧ ¬By n 5
def question (x : Target f) := atFive x.val ∨ atSix x.val

theorem output (x : Target f) :
    question x ↔ possible (index x.val) (low x.val)=true ∧ bit x=true := by
  obtain ⟨mark,shape,_⟩ := x.property
  unfold question atFive atSix
  rw [full5 mark,shape6 mark shape]
  change (_ ∧ index x.val∈VisitCard.fifth ∨ _ ∧ index x.val=182913) ↔ _
  rw [possible,decide_eq_true_eq,bit,fourthBit,decide_eq_true_eq,low]
  unfold Shape at shape
  have a : x.val%32=29 ↔ x.val%8=5 ∧ 8 ≤ x.val%16 := by
    clear * - shape
    rcases shape with h|h|h <;> omega
  have b : x.val%16=9 ↔ x.val%8=1 ∧ 8 ≤ x.val%16 := by
    clear * - x;omega
  rw [a,b]
  clear * - x
  tauto

theorem same_index {x y : Target f} (e : reading x=reading y) :
    index x.val=index y.val :=
  index_same x.property.1 y.property.1 (congrArg Prod.fst e)

theorem one_bit : Decodes (reading (f:=f)) question bit := by
  apply (decodes_iff ..).mpr
  intro x y eq h
  apply propext
  have row : low x.val=low y.val := congrArg Prod.snd eq
  rw [output,output,same_index eq,row,h]

def validSample (q b : ℕ) (yes : Bool) : Bool :=
  let n := witness q b yes
  decide (n%12=5 ∧ (n%8=1 ∨ n%128=125 ∨ n%2048=2037) ∧
    index n=q ∧ low n=b ∧ fourthBit n=yes ∧
    (yes=true ∨ q≠395178 → liveRow (key n)=true))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
set_option Elab.async false in
theorem samples :
    (∀ a ∈ VisitCard.fifth, validSample a 5 true=true ∧ validSample a 5 false=true) ∧
    validSample 182913 1 true=true ∧ validSample 182913 1 false=true := by
  decide +kernel

theorem forced_yes (x : Target f)
    (fix : forced f (index x.val) (low x.val)=true) : atFive x.val := by
  simp only [forced,Bool.and_eq_true,beq_iff_eq,low] at fix
  obtain ⟨⟨active,arm⟩,digit⟩ := fix
  obtain ⟨mark,h,prior⟩ := x.property
  apply (full5 mark).mpr
  have ok := prior active
  have c : Fifth.code x.val=395178 := digit
  have no : x.val%2048≠2037 := fun a => (filtered mark c a).1 ok
  unfold Shape at h
  exact ⟨by omega,by rw [c];decide⟩

theorem same_remainder {y : ℕ} (a : n%12=5) (b : y%12=5)
    (same : index n=index y) : n%1594323=y%1594323 := by
  have full : n%(12*531441)=y%(12*531441) := by
    unfold index at same
    rw [Nat.mod_mul,Nat.mod_mul,a,b,same]
  exact (show n ≡ y [MOD 12*531441] from full).of_dvd (by decide)

theorem both (may : possible q b=true) :
    validSample q b true=true ∧ validSample q b false=true := by
  rw [possible,decide_eq_true_eq] at may
  rcases may with ⟨e,a⟩|⟨e,a⟩
  · rw [e];exact samples.1 q a
  rw [e,a];exact samples.2

theorem present (x : Target f) (yes : Bool)
    (may : possible (index x.val) (low x.val)=true)
    (can : yes=true ∨ forced f (index x.val) (low x.val)=false) :
    ∃ y : Target f, y.val=witness (index x.val) (low x.val) yes ∧
      reading y=reading x ∧ bit y=yes := by
  let q := index x.val
  let b := low x.val
  have h := both (q:=q) (b:=b) may
  have good : validSample q b yes=true := by cases yes <;> tauto
  rw [validSample,decide_eq_true_eq] at good
  obtain ⟨mark,shape,j,r,v,liveIf⟩ := good
  have active : f=true → key (witness q b yes)∈live := by
    intro on
    apply (live_iff _).mp
    apply liveIf
    rcases can with all|openHere
    · exact .inl all
    right
    intro eq
    change forced f q b=false at openHere
    change possible q b=true at may
    simp [forced,on,eq] at openHere
    rw [possible,decide_eq_true_eq] at may
    omega
  exact ⟨⟨_,mark,shape,active⟩,rfl,Prod.ext (same_remainder mark x.property.1 j) r,v⟩

theorem yes_iff (x : Target f) :
    Permits reading blank question x ↔ forced f (index x.val) (low x.val)=true := by
  constructor
  · intro report
    have may := ((output x).mp (report x rfl rfl)).1
    by_contra! h
    obtain ⟨y,_,same,bad⟩ := present x false may (.inr (by simpa using h))
    exact Bool.false_ne_true (bad.symm.trans ((output y).mp (report y same rfl)).2)
  intro choice y same _
  have lowEq : low y.val=low x.val := congrArg Prod.snd same
  exact .inl (forced_yes y (by rw [same_index same,lowEq];exact choice))

theorem no_iff (x : Target f) :
    Permits reading blank (fun y => ¬question y) x ↔
      possible (index x.val) (low x.val)=false := by
  constructor
  · intro report
    by_contra! h
    have may : possible (index x.val) (low x.val)=true := by simpa using h
    obtain ⟨y,_,same,yes⟩ := present x true may (.inl rfl)
    have lowEq : low y.val=low x.val := congrArg Prod.snd same
    exact report y same rfl ((output y).mpr ⟨by rw [same_index same,lowEq];exact may,yes⟩)
  intro miss y same _ claim
  have lowEq : low y.val=low x.val := congrArg Prod.snd same
  have h := ((output y).mp claim).1
  rw [same_index same,lowEq,miss] at h
  contradiction

theorem open_iff (x : Target f) : OpenAt reading blank question x ↔
    openQuestion f (index x.val) (low x.val)=true := by
  rw [OpenAt,yes_iff,no_iff,openQuestion,Bool.and_eq_true,Bool.not_eq_true']
  simp [and_comm]

def candidates := ((182913,1)::VisitCard.fifth.map fun q => (q,5)).toFinset

private theorem supported : (q,b)∈candidates ↔ possible q b=true := by
  simp only [candidates,List.mem_toFinset,List.mem_cons,List.mem_map,
    Prod.mk.injEq,possible,decide_eq_true_eq]
  simp [eq_comm, and_comm,or_comm]

def cards (f : Bool) : Finset (ℕ × ℕ) :=
  (candidates.filter fun z => openQuestion f z.1 z.2).image
    (fun z => ((5+12*z.1)%1594323,z.2))

private theorem coordinate (mark : n%12=5) :
    n%1594323=(5+12*index n)%1594323 := by
  rw [←Nat.mod_mod_of_dvd n (by decide : 1594323∣12*531441),Nat.mod_mul,mark,index]

theorem represented (z : ℕ × ℕ) :
    z∈cards f ↔ ∃ x : Target f, reading x=z ∧ OpenAt reading blank question x := by
  constructor
  · intro h
    obtain ⟨⟨q,b⟩,inside,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨may,ask⟩ := Finset.mem_filter.mp inside
    have good := (both (supported.mp may)).1
    rw [validSample,decide_eq_true_eq] at good
    obtain ⟨m,s,j,r,_,ok⟩ := good
    refine ⟨⟨_,m,s,fun _ => (live_iff _).mp (ok (.inl rfl))⟩,
      Prod.ext ((coordinate m).trans (by rw [j])) r, (open_iff _).mpr ?_⟩
    change openQuestion f (index (witness q b true)) (low (witness q b true))=true
    rwa [j,r]
  rintro ⟨x,rfl,h⟩
  have test := (open_iff x).mp h
  have may := (Bool.and_eq_true_iff.mp test).1
  exact Finset.mem_image.mpr ⟨(index x.val,low x.val),
    Finset.mem_filter.mpr ⟨supported.mpr may,test⟩,
    Prod.ext (coordinate x.property.1).symm rfl⟩

theorem counts :
    (cards false).card=16 ∧ (cards true).card=15 ∧
    cards false = insert (1553495,5) (cards true) := by decide +kernel

#print axioms VisitCardProof.represented
#print axioms VisitCardProof.counts
#print axioms VisitCardProof.one_bit
#print axioms VisitCardProof.forced_yes
#print axioms VisitCardProof.present
#print axioms VisitCardProof.yes_iff
#print axioms VisitCardProof.no_iff
#print axioms VisitCardProof.open_iff
end VisitCardProof
