import ForkReading
import CollatzMarks.FiveExit.Read
import CleanPeaches.Translation.Permits

/-! The alternatives belong to actual ordinary paths in every positive
component, even after fixing the ternary label and a starting floor. -/
namespace ForkReadingProof
open CollatzMarks Beyond FiveExit.Fork ForkReading
open CleanPeaches.Layer
variable {k d n m a z : ℕ}

theorem reads (k m : ℕ) : ForkReading.result k m=FiveExit.Fork.schedule k m := by
  simp [ForkReading.result,FiveExit.Fork.schedule,and_assoc]

theorem alternatives (v : View) (hi : 10≤k) (tag : a%3^d≤1) (pos : 0<z) (B : ℕ)
    (o : Option ℕ) :
    o∈answers k v ↔ ∃ n>B, ∃ m, Track n k m ∧ observe v m=v ∧
      n%3^d=a%3^d ∧ Meet n z ∧ Result n k d o := by
  simp only [answers,List.mem_eraseDups,List.mem_map,List.mem_filter,List.mem_range,
    beq_iff_eq,reads]
  constructor
  · rintro ⟨r,⟨lo,visible⟩,rfl⟩
    obtain ⟨x,big,u,path,equal,rem,join⟩ := realize pos k d a r B
    refine ⟨x,big,u,path,?_,rem,join,?_⟩
    · unfold observe at visible ⊢
      rwa [equal]
    rw [←same equal]
    exact through path hi (rem.le.trans tag)
  rintro ⟨x,_,u,path,visible,rem,_,yes⟩
  refine ⟨u%16,⟨Nat.mod_lt _ (by decide),?_⟩,?_⟩
  · unfold observe at visible ⊢
    rwa [Nat.mod_mod]
  rw [same (Nat.mod_mod u 16)]
  exact unique (through path hi (rem.le.trans tag)) yes

structure Case (k d : ℕ) where
  start : ℕ
  tail : ℕ
  path : Track start k tail
  tag : start%3^d≤1

def seen (v : View) (x : Case k d) := observe v x.tail
def trits (x : Case k d) := x.start%3^d
def meets (x : Case k d) := ¬Clear x.start d (12*k+16)

theorem open_iff (v : View) (hi : 10≤k) (x : Case k d) (valid : seen v x=v) :
    OpenAt (seen v) trits meets x ↔
      none∈answers k v ∧ ∃ j, some j∈answers k v := by
  have atView := alternatives v hi x.tag (by decide : 0<1) 0
  have find (o : Option ℕ) (h : o∈answers k v) :
      ∃ y : Case k d, seen v y=seen v x ∧ trits y=trits x ∧
        FiveExit.Fork.schedule k y.tail=o := by
    obtain ⟨n,_,m,path,showing,rem,_,yes⟩ := (atView o).mp h
    refine ⟨⟨n,m,path,rem.le.trans x.tag⟩,showing.trans valid.symm,rem,?_⟩
    exact unique (through path hi (rem.le.trans x.tag)) yes
  have here (y : Case k d) (shown : seen v y=seen v x) :
      FiveExit.Fork.schedule k y.tail∈answers k v := by
    have vis : observe v y.tail=v := shown.trans valid
    simp only [answers,List.mem_eraseDups,List.mem_map,List.mem_filter,List.mem_range,beq_iff_eq,reads]
    refine ⟨y.tail%16,⟨Nat.mod_lt _ (by decide),?_⟩,same (Nat.mod_mod _ _) k⟩
    unfold observe at vis ⊢
    rwa [Nat.mod_mod]
  constructor
  · rintro ⟨no,yes⟩
    constructor
    · by_contra absent
      apply no
      intro y eq _
      rw [meets,missed y.path hi y.tag]
      exact fun h => absent (h ▸ here y eq)
    by_contra absent
    apply yes
    intro y eq _
    rw [meets,missed y.path hi y.tag,not_not]
    have mem := here y eq
    cases h : FiveExit.Fork.schedule k y.tail with
    | none => rfl
    | some i => rw [h] at mem;exact (absent ⟨i,mem⟩).elim
  rintro ⟨no,i,yes⟩
  obtain ⟨y,eq,tag,absent⟩ := find _ no
  obtain ⟨w,eq',tag',present⟩ := find _ yes
  exact ⟨fun p => p y eq tag ((missed y.path hi y.tag).mpr absent),
    fun p => p w eq' tag' (fun r => by
      have := (missed w.path hi w.tag).mp r
      rw [present] at this
      contradiction)⟩

def single (i : ℕ) (flag : Bool) : View :=
  [3,2,1,0].map fun bit => if bit=i then some flag else none

/-- At k=10, only one of the eight possible single-bit reports
settles the clock question. Digits are numbered from zero. -/
theorem one_bit :
    ∀ i∈List.range 4, ∀ flag∈[true,false],
      ((answers 10 (single i flag)).length=1 ↔ i=1 ∧ flag=false) ∧
      (i=1 → flag=false → answers 10 (single i flag)=[none]) := by
  decide +kernel

end ForkReadingProof
