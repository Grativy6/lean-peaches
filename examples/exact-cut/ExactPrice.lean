import FourWitnesses

namespace ExactCut
open Seven MissingReply CleanPeaches.CorpusReceipt

abbrev World (m d : ℕ) := {s : Model × Finset ℕ // exactLoss (row m s.1) s.2 d}

def truth {m d : ℕ} (s : World m d) := answer s.val.2
def label {m d : ℕ} (s : World m d) := s.val.1
def solves (m d : ℕ) (xs : List ℕ) (e f : ℕ) :=
  Decodes (fun w : Record (@truth m d) xs e f => w.val.2)
    (fun w => label w.val.1) (fun _ => ())

open scoped Classical in
noncomputable def charge (zone : ℕ → Prop) : List ℕ → ℕ
  | [] => 0
  | x::xs => charge zone xs + if zone x then 1 else 0

theorem pay {m d : ℕ} (hm : 2 ≤ m) {e f : ℕ} {xs : List ℕ} (ok : solves m d xs e f)
    {zone : ℕ → Prop} (w : pairIn m d zone) : gap e f ≤ charge zone xs := by
  classical
  obtain ⟨i,u,v,ne,hu,hv,h⟩ := w
  let r : World m d := ⟨(i,_),(lists hm i _).mpr ⟨u,hu,rfl⟩⟩
  let s : World m d := ⟨(2,_),(lists hm 2 _).mpr ⟨v,hv,rfl⟩⟩
  apply ((target_iff (@truth m d) label xs e f).mp ok r s ne).trans
  clear ok
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.filter_cons,charge]
    split_ifs with z yes yes
    · simpa only [List.length_cons,Nat.succ_le_succ_iff] using ih
    · have bad := bne_iff_ne.mp z
      change answer (atCut m i u d) x ≠ answer (atCut m 2 v d) x at bad
      exact (yes (h x (by simpa [answer] using bad))).elim
    · omega
    exact ih

theorem budget {m : ℕ} (hm : 2 ≤ m) (d : ℕ) (xs : List ℕ) :
    charge (outer m d) xs + charge (inner m d) xs +
    charge (fun x => x ≤ 4*m+1 ∧ outer m d (flipAt m x)) xs +
    charge (fun x => x ≤ 4*m+1 ∧ inner m d (flipAt m x)) xs ≤ xs.length := by
  classical
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨localPair,cross⟩ := zones (d:=d) hm x
    have opp := (zones (d:=d) hm (flipAt m x)).1
    simp only [charge,List.length_cons]
    split_ifs <;> first | omega | tauto

theorem minimum {m d : ℕ} (hm : 2 ≤ m) (lo : m ≤ d) (hi : d < 2*m) (e f : ℕ) :
    IsLeast {n | ∃ xs : List ℕ, xs.length = n ∧ solves m d xs e f} (4*gap e f) := by
  constructor
  · let xs := FourAddresses.batch m (gap e f)
    refine ⟨xs,FourAddresses.length_batch m _,?_⟩
    have ok := (FourAddresses.criterion hm (hm.trans lo) hi xs).mpr
      (fun _ hx => FourAddresses.count_batch _ hx)
    apply (target_iff (@truth m d) label xs e f).mpr
    intro a b ne
    exact (target_iff (@FourAddresses.truth m d) FourAddresses.label xs e f).mp ok
      ⟨a.val,a.property.1⟩ ⟨b.val,b.property.1⟩ ne
  rintro _ ⟨xs,rfl,ok⟩
  have p := outer_pair hm lo hi
  have q := inner_pair hm lo hi
  have u := pay hm ok p
  have v := pay hm ok q
  have w := pay hm ok (reflect hm p)
  have z := pay hm ok (reflect hm q)
  have bound := budget hm d xs
  omega

theorem seventeen :
    IsLeast {n | ∃ xs : List ℕ, xs.length = n ∧ solves 16 17 xs 0 1} 12 :=
  minimum (m:=16) (d:=17) (by decide) (by decide) (by decide) 0 1
end ExactCut
