import FirstGap
import SharedTest
import LastBit
import FourTests

/-! Same finite population, two different restrictions on the sender.
The unrestricted version is the original Single-Cut comparison. -/
namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open CleanPeaches.CorpusReceipt
open Finset

/-- A direct application of the public formalization of SCT-29.
No restriction here forces the receipt to factor through prior. -/
theorem unrestricted {d : ℕ} {I T : Type} [Fintype I] [Fintype T]
    (s : I → AtGap d) (cap : Width d (Fintype.card T)) :
    ∃ r : I → T, Decodes (fun i => current (s i).val) (fun i => (s i).val.p) r := by
  apply (alphabet_iff ..).mpr
  intro y
  apply cap
  · intro p m
    obtain ⟨i,_,rfl⟩ := (mem_answers ..).mp m
    have bound : gap (s i).val + 1 < (s i).val.p := (s i).val.ok.2.2
    rw [(s i).property] at bound
    exact ⟨(s i).val.ok.1,bound⟩
  · refine ⟨y,?_⟩
    intro p m
    obtain ⟨i,h,e⟩ := (mem_answers ..).mp m
    exact ⟨(s i).val,e,(s i).property,h⟩

def trial : Fin 10 → AtGap 22
  | 0 => ⟨⟨51,29,1073,by norm_num [target],by decide⟩,rfl⟩
  | 1 => ⟨⟨59,37,1073,by norm_num [target],by decide⟩,rfl⟩
  | 2 => ⟨⟨59,37,1961,by norm_num [target],by decide⟩,rfl⟩
  | 3 => ⟨⟨75,53,1961,by norm_num [target],by decide⟩,rfl⟩
  | 4 => ⟨⟨75,53,1643,by norm_num [target],by decide⟩,rfl⟩
  | 5 => ⟨⟨53,31,1643,by norm_num [target],by decide⟩,rfl⟩
  | 6 => ⟨⟨53,31,1271,by norm_num [target],by decide⟩,rfl⟩
  | 7 => ⟨⟨63,41,1271,by norm_num [target],by decide⟩,rfl⟩
  | 8 => ⟨⟨63,41,1189,by norm_num [target],by decide⟩,rfl⟩
  | 9 => ⟨⟨51,29,1189,by norm_num [target],by decide⟩,rfl⟩

def last (i : Fin 10) := current (trial i).val
def old (i : Fin 10) := prior (trial i).val
def goal (i : Fin 10) := (trial i).val.p

theorem two_symbols : ∃ r : Fin 10 → Bool, Decodes last goal r := by
  apply unrestricted trial
  simpa using two

theorem no_local (code : ℕ → Bool) : ¬Decodes last goal (fun i => code (old i)) := by
  intro ok
  have diff (i j : Fin 10) (p q : ℕ) (h : last i = last j ∧ old i = p ∧ old j = q ∧
      goal i ≠ goal j) : code p ≠ code q := by
    obtain ⟨t,rfl,rfl,ne⟩ := h
    exact fun e => ne ((decodes_iff ..).mp ok i j t e)
  have d0 := diff 0 1 37 29 (by decide +kernel)
  have d1 := diff 2 3 53 37 (by decide +kernel)
  have d2 := diff 4 5 31 53 (by decide +kernel)
  have d3 := diff 6 7 41 31 (by decide +kernel)
  have d4 := diff 8 9 29 41 (by decide +kernel)
  have same : ∀ i j k : Bool, i ≠ j → k ≠ j → i=k := by decide
  exact d4 ((same _ _ _ d0.symm d1).trans (same _ _ _ d2.symm d3))

theorem three_symbols : Decodes last goal (fun i => stamp 22 ink (old i)) := by
  apply (decodes_iff ..).mpr
  exact fun i j a b => (decodes_iff ..).mp gap22.2.2.2.1 (trial i) (trial j) b a

#print axioms two_symbols
#print axioms no_local
#print axioms three_symbols
end PrimeWorkshop.Loop
