import FiveChoice
import CollatzMarks.FiveExit.Example
import CleanPeaches.Translation.Permits

/-! The unobserved bit is necessary exactly from the ninth
block onward for the specified deadline question. -/
namespace FiveChoiceProof
open CollatzMarks Beyond FiveExit
open CleanPeaches.CorpusReceipt CleanPeaches.Layer
variable {k d : ℕ}

abbrev Input (k d : ℕ) := {n : ℕ // FiveExit.Card k d n}
def bits (b : ℕ) (x : Input k d) := x.val%2^(7*k+b)
def trits (x : Input k d) := x.val%3^d
def answer (x : Input k d) := ¬Clear x.val d (FiveChoice.askAt k)

theorem timing (k : ℕ) : FiveChoice.askAt k=FiveExit.cut k := by
  unfold FiveChoice.askAt FiveExit.cut FiveExit.deadline;split_ifs <;> omega

theorem small (x : Input k d) (hi : 3≤k) (lo : k<9) :
    ∀ j, Clear x.val d j ↔ j<FiveChoice.askAt k := by
  rw [timing,FiveExit.cut,if_neg (by omega)]
  exact x.property.short hi lo

theorem precise (x : Input k d) (hi : 3≤k) :
    OpenAt (bits 10) trits answer x ↔ 9≤k := by
  constructor
  · intro gap
    by_contra! low
    exact gap.1 (fun y _ _ => (small y hi low _).not.mpr (lt_irrefl _))
  intro high
  obtain ⟨n,_,ok,same,tag,_,flip⟩ := x.property.opposite high (by decide : 0<1) x.val
  let y : Input k d := ⟨n,ok⟩
  have diff : answer y ↔ ¬answer x := by
    rw [answer,answer,timing,not_not]
    exact flip
  exact ⟨fun allow => diff.mp (allow y same tag) (allow x rfl rfl),
    fun deny => deny y same tag (diff.mpr (deny x rfl rfl))⟩

theorem enough (hi : 3≤k) (d : ℕ) :
    Decodes (bits (k:=k) (d:=d) 11) answer trits := by
  apply (decodes_iff ..).mpr
  intro x y eq _
  apply propext
  by_cases high : 9≤k
  · rw [answer,answer,timing]
    exact x.property.read y.property high eq
  exact iff_of_true ((small x hi (by omega) _).not.mpr (lt_irrefl _))
    ((small y hi (by omega) _).not.mpr (lt_irrefl _))

theorem omitted (x : Input k d) (hi : 3≤k) :
    (FiveChoice.arrives k none=none ↔ OpenAt (bits 10) trits answer x) ∧
    (FiveChoice.arrives k none=some true → answer x) := by
  rw [precise x hi,FiveChoice.arrives]
  split
  · exact ⟨by simp;omega,fun _ => (small x hi (by omega) _).not.mpr (lt_irrefl _)⟩
  exact ⟨by simp;omega,by simp⟩

theorem supplied {n x : ℕ} (c : Chain n (pairs k) x) (hi : 3≤k)
    (tag : n%3^d≤1) (lo : x%1024=453) (b : Bool)
    (read : x%2048=if b then 1477 else 453) :
    FiveChoice.arrives k (some b)=some true ↔ ¬Clear n d (FiveChoice.askAt k) := by
  have mark : FiveExit.Card k d n :=
    ⟨(label_iff (by decide : 453%2=1) (by decide : 0<10)).mpr ⟨_,c,lo⟩,tag⟩
  by_cases low : k≤8
  · exact iff_of_true (by simp [FiveChoice.arrives,low])
      ((small (⟨n,mark⟩ : Input k d) hi (by omega) _).not.mpr (lt_irrefl _))
  have band := initial c.head tag (by decide : 0<8)
  rw [timing,FiveExit.cut,FiveExit.reverse c (by omega) lo band,read]
  cases b <;> by_cases eq : k=9 <;> simp [FiveChoice.arrives,low,eq]

theorem ninth {n x : ℕ} (c : Chain n (pairs 9) x) (tag : n%3^d≤1)
    (high : x%2048=1477) (j : ℕ) : Clear n d j ↔ j<121 :=
  FiveExit.sharp c (by decide) high (initial c.head tag (by decide)) j

end FiveChoiceProof
