import Strip
import CleanPeaches.Translation.Disclosure
import Corners
import Lean.Util.CollectAxioms

/-! An information boundary. A recipient who can recover the target while
retaining both raw rows can also recover the parameter below one period. -/
noncomputable section
namespace TwoPrimes
open CleanPeaches.CorpusReceipt

variable {p q D : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- The two ordered observations together are exactly a remainder, even
when more than one period is admitted. -/
theorem joint {a b : ℕ} (h : Frame p q) (ha : Admitted p q D a) (hb : Admitted p q D b) :
    (raw p q a = raw p q b ∧ target p q a = target p q b) ↔ a ≡ b [MOD p*q] := by
  rw [raw_pair ha,answer h ha hb,← Nat.modEq_and_modEq_iff_modEq_mul h.cop]
  have t := turn (b:=b) h.low h.p4 ha.2.2.1
  have u := turn (b:=b) (h.low.trans h.lt.le) h.q4 ha.2.2.2
  constructor
  · rintro ⟨⟨m,n⟩,x,y⟩
    exact ⟨(t m).1.mp x,(u n).1.mp y⟩
  · rintro ⟨m,n⟩
    exact ⟨⟨Or.inl m,Or.inl n⟩,(t (Or.inl m)).1.mpr m,(u (Or.inl n)).1.mpr n⟩

/-- At a fixed state, can a sender choose a correct code that leaves
the source undetermined? This criterion applies to any viable alphabet. -/
theorem forced_here {R : Type} (h : Frame p q) (x : Source p q D)
    (possible : ∃ r : Source p q D → R, Decodes (fun d => raw p q d.val)
      (fun d => target p q d.val) r) :
    (∀ r : Source p q D → R, Decodes (fun d => raw p q d.val)
      (fun d => target p q d.val) r →
      CleanPeaches.Disclosure.KnownAt (fun d => raw p q d.val) Subtype.val r x) ↔
      x.val ≤ p*q ∧ D < x.val + p*q := by
  rw [← CleanPeaches.Disclosure.unavoidable Subtype.val x possible]
  have period := h.period
  have xp := x.property.1
  have xd := x.property.2.1
  constructor
  · intro unique
    have eq (n : ℕ) (pos : 0 < n) (cap : n ≤ D) (m : n ≡ x.val [MOD p*q]) : n = x.val := by
      obtain ⟨left,right⟩ := (Nat.modEq_and_modEq_iff_modEq_mul h.cop).mpr m.symm
      have adm : Admitted p q D n := ⟨pos,cap,inherited (Or.inl left) x.property.2.2.1,
        inherited (Or.inl right) x.property.2.2.2⟩
      obtain ⟨a,b⟩ := (joint h adm x.property).mpr m
      exact unique ⟨n,adm⟩ a b
    constructor
    · by_contra! bad
      have := eq (x.val-p*q) (by omega) (by omega)
        ((Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show x.val-(x.val-p*q) = p*q by omega]))
      omega
    · by_contra! bad
      have := eq (x.val+p*q) (by omega) bad
        ((Nat.modEq_iff_dvd' (by omega : x.val ≤ x.val+p*q)).mpr
          (by rw [Nat.add_sub_cancel_left])).symm
      omega
  · rintro ⟨first,last⟩ y a b
    have same := (joint h y.property x.property).mp ⟨a,b⟩
    have yp := y.property.1
    have yd := y.property.2.1
    rcases lt_trichotomy y.val x.val with lo|eq|hi
    · have := Nat.le_of_dvd (by omega : 0 < x.val-y.val) ((Nat.modEq_iff_dvd' lo.le).mp same)
      omega
    · exact eq
    · have := Nat.le_of_dvd (by omega : 0 < y.val-x.val) ((Nat.modEq_iff_dvd' hi.le).mp same.symm)
      omega

theorem exposure {R : Type} (h : Frame p q) (short : D < p*q)
    (msg : Source p q D → R)
    (works : Decodes (fun d : Source p q D => raw p q d.val)
      (fun d => target p q d.val) msg) :
    Decodes (fun d : Source p q D => raw p q d.val) Subtype.val msg := by
  apply (decodes_iff ..).mpr
  intro i j read packet
  exact force h i.property j.property ((raw_pair i.property).mp read)
    (lt_of_le_of_lt i.property.2.1 short) (lt_of_le_of_lt j.property.2.1 short)
    ((decodes_iff ..).mp works i j read packet)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The two thresholds for 7 and 11. -/
theorem at_seven_eleven {bits D : ℕ} :
    Fits 7 11 D bits ↔ (if D < 9 then 0 else if D < 39 then 1 else 2) ≤ bits := by
  have h : Frame 7 11 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  rw [exact_price h,fee]
  split_ifs <;> omega

open Lean in
run_cmd do
  let results := [``Frame.cop,``Frame.period,``match_symm,``together_symm,
    ``sum_match,``inherited,``first_lower,``first_pair,``three,``raw_iff,``raw_pair,
    ``turn,``aligned_iff,``answer,``force,``parity_reads,``exact_price,
    ``lamp,``strip_exact,``four_threshold,``joint,``forced_here,``exposure,``at_seven_eleven,
    ``CleanPeaches.Disclosure.works,``CleanPeaches.Disclosure.forced,``CleanPeaches.Disclosure.same_knowledge,
    ``CleanPeaches.Disclosure.exact_of_decoder,``CleanPeaches.Disclosure.unavoidable,
    ``CleanPeaches.Disclosure.exact_price]
  for c in results do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{results.length} named results checked."
end TwoPrimes
