import Fixed
import Targets

/-! Two stages of damage, fixed questions. The reader has no prior mark,
no exact count of losses and no observations other than the replies. -/
namespace FourAddresses
open Seven MissingReply CleanPeaches.CorpusReceipt

abbrev Source (m d : ℕ) := {s : Model × Finset ℕ // stretch d (row m s.1) s.2}
def truth {m d : ℕ} (s : Source m d) := answer s.val.2
def label {m d : ℕ} (s : Source m d) := s.val.1
def worksOn (m d : ℕ) (xs : List ℕ) (e f : ℕ) :=
  Decodes (fun w : Record (@truth m d) xs e f => w.val.2)
    (fun w => label w.val.1) (fun _ => ())

def copies (xs : List ℕ) (x : ℕ) := (xs.filter fun t => t == x).length
def four (m : ℕ) : Finset ℕ := {1,4*m,m,3*m+1}

theorem middle {m d : ℕ} (hd : 2 ≤ d) (i : Model) :
    stretch d (row m i) (row m i \ holes m 2) := by
  have sub : row m i \ (row m i \ holes m 2) ⊆ holes m 2 := by
    intro x hx
    simp only [Finset.mem_sdiff] at hx
    tauto
  have shape : holes m 2 = {2*m,2*m+1} := by
    have e : right m 2 = 2*m+1 := by norm_num [right,left]; omega
    rw [holes,e]
    rfl
  have size2 : (holes m 2).card = 2 := by
    rw [shape,Finset.card_pair (by omega)]
  refine ⟨⟨Finset.sdiff_subset, (Finset.card_le_card sub).trans (size2.le.trans hd)⟩,?_⟩
  intro a b ha hb x _ l u hx
  have za := sub ha
  have zb := sub hb
  have zx := (Finset.mem_sdiff.mp hx).2
  simp [shape] at za zb zx
  omega

theorem endpoint {m x : ℕ} (hm : 2 ≤ m) (hx : x ∈ four m) :
    ∃ i : Model, i ≠ 2 ∧ ∃ y, x ≠ y ∧ holes m i = {x,y} := by
  have e : right m 1 = 3*m+1 := by norm_num [right,left]; omega
  have a : holes m 0 = {1,4*m} := by simp [holes,right,left]
  have b : holes m 1 = {m,3*m+1} := by rw [holes,e]; rfl
  simp [four] at hx
  rcases hx with z|z|z|z <;> subst x
  · exact ⟨0,by decide,4*m,by omega,a⟩
  · exact ⟨0,by decide,1,by omega,by rw [a,Finset.pair_comm]⟩
  · exact ⟨1,by decide,3*m+1,by omega,b⟩
  exact ⟨1,by decide,m,by omega,by rw [b,Finset.pair_comm]⟩

theorem isolate {m d x : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) (hx : x ∈ four m) :
    ∃ a b : Source m d, label a ≠ label b ∧ ∀ t, (truth a t != truth b t) = (t == x) := by
  obtain ⟨i,ne,y,xy,h⟩ := endpoint hm hx
  refine ⟨⟨(i,_),middle hd i⟩,⟨(2,_),single (by omega : 1 ≤ d) (row m 2) y⟩,ne,?_⟩
  have eq : row m i \ holes m 2 = ((row m 2).erase y).erase x := by
    ext t
    simp [row,h]
    tauto
  have mem : x ∈ (row m 2).erase y :=
    Finset.mem_erase.mpr ⟨xy,apart hm ne (show x ∈ holes m i by simp [h])⟩
  intro t
  change (answer (row m i \ holes m 2) t != answer ((row m 2).erase y) t) = _
  rw [eq]
  by_cases diff : t = x
  · subst t
    simp [answer,mem]
  simp [answer,diff]

theorem need {m d e f : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) {xs : List ℕ}
    (ok : worksOn m d xs e f) (x : ℕ) (hx : x ∈ four m) :
    gap e f ≤ copies xs x := by
  obtain ⟨a,b,ne,t⟩ := isolate hm hd hx
  have h := (target_iff (@truth m d) label xs e f).mp ok a b ne
  simpa only [copies,t] using h

theorem different {m d : ℕ} (hm : 2 ≤ m) (small : d < 2*m)
    (a b : Source m d) (ne : label a ≠ label b) :
    ∃ x ∈ four m, truth a x ≠ truth b x := by
  by_contra! bad
  apply ne
  apply enough hm small _ _ _ _ a.property b.property
  intro x hx
  simpa [truth,answer] using bad x hx

theorem criterion {m d e f : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) (small : d < 2*m) (xs : List ℕ) :
    worksOn m d xs e f ↔ ∀ x ∈ four m, gap e f ≤ copies xs x := by
  refine ⟨fun h => need hm hd h,?_⟩
  intro ok
  apply (target_iff (@truth m d) label xs e f).mpr
  intro a b ne
  obtain ⟨x,hx,sep⟩ := different hm small a b ne
  apply (ok x hx).trans
  clear ok
  unfold copies
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.filter_cons]
    split_ifs with h k k
    · simpa only [List.length_cons,Nat.succ_le_succ_iff] using ih
    · have eq := beq_iff_eq.mp h
      subst y
      exact (k (bne_iff_ne.mpr sep)).elim
    · simp only [List.length_cons]
      omega
    exact ih
end FourAddresses
