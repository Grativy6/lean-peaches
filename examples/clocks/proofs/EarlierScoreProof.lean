import EarlierScore
import CollatzMarks.SievePath.Screen
import CleanPeaches.Translation.Permits

/-! The reader returns the first low score, if any. A tied endpoint
can mask a different prefix. The bit indicating a prior crossing
settles exactly that question. -/
namespace EarlierScoreProof
open CollatzMarks SievePath EarlierScore
open CleanPeaches.Layer CleanPeaches.CorpusReceipt
open private odds_next from CollatzMarks.Thin
variable {n t d i j : ℕ}

def Low (n i : ℕ) := 11 ≤ i ∧ Thin.odds i n<bar (i-11)

theorem trace (n j : ℕ) :
    (scan n j).value=(shortcut^[j]) n ∧
      (scan n j).score=Thin.odds j n := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [scan,tick,Function.iterate_succ_apply',odds_next,ih.1,ih.2]
    simp only [shortcut,oddUpdate,and_self]

theorem one_more (n j : ℕ) :
    (scan n (j+1)).first =
      if 11≤j+1 ∧ Thin.odds (j+1) n<bar (j+1-11) then
        (scan n j).first.or (some (j+1))
      else (scan n j).first := by
  simp [scan,tick,odds_next,(trace n j).1,(trace n j).2,oddUpdate,bar,EarlierScore.needed]

theorem earliest (n j : ℕ) :
    (∀ l, (scan n j).first=some l → l≤j ∧ Low n l) ∧
    (∀ i ≤ j, Low n i → ∃ l ≤ i, (scan n j).first=some l) := by
  induction j with
  | zero => simp [scan,Low]
  | succ j ih =>
    rw [one_more]
    split
    · next low =>
      cases old : (scan n j).first with
      | none =>
        constructor
        · intro l eq
          have same : j+1=l := Option.some.inj eq
          exact ⟨by omega,same ▸ low⟩
        intro i le below
        rcases le.eq_or_lt with rfl|lt
        · exact ⟨_,le_refl _,rfl⟩
        obtain ⟨_,_,bad⟩ := ih.2 i (by omega) below
        rw [old] at bad;contradiction
      | some f =>
        obtain ⟨bound,yes⟩ := ih.1 f old
        constructor
        · intro l eq
          have same : f=l := Option.some.inj eq
          exact ⟨by omega,same ▸ yes⟩
        intro i le below
        by_cases early : i≤j
        · obtain ⟨l,lt,eq⟩ := ih.2 i early below
          rw [old] at eq
          exact ⟨l,lt,eq⟩
        exact ⟨f,by omega,rfl⟩
    next above =>
      constructor
      · intro l eq
        obtain ⟨lt,bad⟩ := ih.1 l eq
        exact ⟨by omega,bad⟩
      intro i le below
      have : i≠j+1 := by rintro rfl;exact above below
      exact ih.2 i (by omega) below

theorem kept (t d : ℕ) :
    (scan (number t) (11+d)).first=none ↔ alive 236201 d t := by
  constructor
  · intro no i le
    by_contra! bad
    have low : Low (number t) (11+i) := by
      refine ⟨by omega,?_⟩
      rw [Nat.add_sub_cancel_left]
      exact bad
    obtain ⟨_,_,hit⟩ := (earliest _ _).2 _ (by omega : 11+i≤11+d) low
    rw [no] at hit;contradiction
  intro good
  cases eq : (scan (number t) (11+d)).first with
  | none => rfl
  | some l =>
    obtain ⟨hi,lo,bad⟩ := (earliest _ _).1 l eq
    have h := good (l-11) (by omega)
    unfold Thin.score at h
    rw [Nat.add_sub_of_le lo] at h
    exact (bad.not_ge h).elim

theorem checks (t d : ℕ) :
    openAt t d=true ↔ t%2^d∈screen 236201 d := by
  simp only [openAt,branch,Bool.and_eq_true,Option.isNone_iff_eq_none,kept,Bool.not_eq_true']
  rw [screen]
  split
  · next h =>
    rw [rest,Finset.mem_filter,survivors,Finset.mem_filter,Finset.mem_range,periodic,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h.2)]
    simp [h.2,key,Nat.mod_lt _ (Nat.two_pow_pos d)]
  next h =>
    simp [show ¬33≤d by omega,survivors,Nat.mod_lt _ (Nat.two_pow_pos d),periodic]

theorem sound (out : openAt t d=false) : Thin.Resolved (number t) := by
  apply SievePath.miss (a:=236201) (t:=t) (d:=d) (by unfold Thin.start;omega)
  rw [←checks,out];decide

def finalScore (t : ℕ) := (scan (number t) 35).score
def lowBits (t : ℕ) := t%2^21
def passed (t : ℕ) := alive 236201 24 t
def mark (t : ℕ) := (scan (number t) 35).first.isNone

theorem same_receipt :
    lowBits 1339236=lowBits 3436388 ∧ finalScore 1339236=20 ∧
    finalScore 3436388=20 ∧ (scan (number 1339236) 35).first=some 34 ∧
    (scan (number 3436388) 35).first=none := by decide +kernel

theorem unresolved : OpenAt finalScore lowBits passed 1339236 := by
  obtain ⟨eq,l,r,no,yes⟩ := same_receipt
  have bad : ¬passed 1339236 := by
    rw [passed,←kept,no];simp
  have good : passed 3436388 := (kept _ _).mp yes
  exact ⟨fun proof => bad (proof _ rfl rfl),
    fun disprove => disprove 3436388 (r.trans l.symm) eq.symm good⟩

theorem one_bit : Decodes finalScore passed mark := by
  apply (decodes_iff ..).mpr
  intro x y _ eq
  apply propext
  unfold passed
  rw [←kept,←kept,←Option.isNone_iff_eq_none,←Option.isNone_iff_eq_none]
  exact iff_of_eq (congrArg (· = true) eq)

theorem independent :
    alive 236201 33 key ∧ openAt key 33=false ∧ Thin.Resolved (number key) :=
  ⟨by decide +kernel,by decide +kernel,sound (d:=33) (by decide +kernel)⟩

#print axioms EarlierScoreProof.sound
#print axioms EarlierScoreProof.unresolved
#print axioms EarlierScoreProof.one_bit

end EarlierScoreProof
