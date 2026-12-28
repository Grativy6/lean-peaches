import NextPrime
import PaceCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the original ring contract with Room B's universal clock.
Bit zero is always the final change, read in the direction of time. -/
namespace TwoReaders

def allN (p : Nat → Prop) := ∀ n, p n
def iffP (p q : Prop) := p ↔ q
def both (p q : Prop) := p ∧ q
def deny (p : Prop) := ¬p
def soon (n h : Nat) := n + 1 < h
def prime (h : Nat) := Nat.Prime h
def handoff := First.worksAt
def seen := PaceCut.Visible
def reader : Nat → Prop
  | 0 => True
  | h+1 => ∃ F : RingJob.Word (h+1) → Fin (h+1), RingJob.correct F
def earliest := First.first
def timely := PaceCut.First
def noPace (h : Nat) := ¬ ∃ r f : Nat, r < h ∧ 0 < f ∧ f ≤ r ∧ f+1 < h

abbrev History := Nat → Bool
def record (w : History) : Nat → Nat × Nat
  | 0 => (0,0)
  | t+1 => let past := record w t
           if w (t+1) then (past.1 + 1,t+1) else past
def anyHistory (p : History → Prop) := ∃ w, p w
def composite := PaceCut.Factor
def large (h : Nat) := 4 < h
def ready (h : Nat) (w : History) :=
  let p := record w (h-1)
  w 0 = true ∧ 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < h ∧ p.1 + 1 < h ∧
    ∃ i : Fin h, w i.val = false
def quiet (h : Nat) (w : History) :=
  let p := record w (h-1)
  p.1 * h = (p.1+1) * p.2
def twins (h : Nat) (w : History) := ∃ d : Fin h, 0 < d.val ∧
  ∀ i : Fin h, w ((d.val+i.val)%h) = w i.val
def onceAround (i : Nat) := decide (i = 0 ∨ i = 1 ∨ i = 4)
def twiceAround (i : Nat) := decide (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4)

def TranslateLaw : Prop :=
  allN (fun n => allN (fun h =>
    iffP (handoff n h) (both (soon n h) (prime h))))

def ReaderLaw : Prop :=
  allN (fun h => iffP (reader h) (seen h))

def JointLaw : Prop :=
  allN (fun n => allN (fun h =>
    iffP (handoff n h) (both (soon n h) (seen h))))

def FirstLaw : Prop :=
  both (earliest 16 19) (timely 17 19)

def EmptyLaw : Prop :=
  both (noPace 2) (both (seen 2) (handoff 0 2))

def SeventeenLaw : Prop :=
  both (seen 17) (both (reader 17) (deny (handoff 16 17)))

def SixLaw : Prop :=
  both (both (ready 6 onceAround) (both (quiet 6 onceAround) (deny (twins 6 onceAround))))
       (both (ready 6 twiceAround) (both (deny (quiet 6 twiceAround)) (twins 6 twiceAround)))

def LaterLaw : Prop :=
  both (handoff 16 23) (deny (earliest 16 23))

def ClockOnlyLaw : Prop :=
  allN (fun h => iffP
    (anyHistory (fun w => both (ready h w) (both (quiet h w) (deny (twins h w)))))
    (both (large h) (composite h)))

def RingOnlyLaw : Prop :=
  allN (fun h => iffP
    (anyHistory (fun w => both (ready h w) (both (deny (quiet h w)) (twins h w))))
    (both (large h) (composite h)))

theorem translate_law : TranslateLaw := by
  intro n h
  exact NextPrime.translate n h

theorem pace_prime {h : Nat} (hh : 2 ≤ h) : seen h ↔ prime h := by
  change PaceCut.Visible h ↔ Nat.Prime h
  rw [show PaceCut.Visible h ↔ ¬ PaceCut.Factor h from PaceCut.ordinary_law h, Nat.prime_def_lt']
  constructor
  · intro none
    refine ⟨hh, ?_⟩
    rintro m hm lt ⟨d,eq⟩
    have hd : 2 ≤ d := by
      by_contra bad
      have : d=0 ∨ d=1 := by omega
      rcases this with e|e <;> simp [e] at eq <;> omega
    exact none ⟨m,d,hm,hd,eq⟩
  · rintro ⟨_,only⟩ ⟨m,d,hm,hd,eq⟩
    change 2 ≤ m at hm
    change 2 ≤ d at hd
    change h = m*d at eq
    have : m < h := by
      rw [eq]
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d from hd) (show 0 < m by omega)
    exact only m hm this ⟨d,eq⟩

theorem coverage_law_helper (n h : Nat) : handoff n h ↔ soon n h ∧ reader h := by
  cases h with
  | zero => simp [handoff,First.worksAt,soon]
  | succ h =>
    change RingJob.coverage n (h+1) ∧ _ ↔ _ ∧ _
    rw [RingJob.covers_iff]
    rfl

theorem reader_law : ReaderLaw := by
  intro h
  change reader h ↔ seen h
  match h with
  | 0 => exact iff_of_true trivial PaceCut.empty_law.1
  | 1 =>
    refine iff_of_true ?_ PaceCut.empty_law.2.1
    change ∃ F : RingJob.Word 1 → Fin 1, RingJob.correct F
    apply (Selection.selector_iff 1).mpr
    exact fun _ _ _ _ => Subsingleton.elim _ _
  | h+2 =>
    have room : soon 0 (h+2) := by unfold soon; omega
    have p := pace_prime (show 2 ≤ h+2 by omega)
    have r : handoff 0 (h+2) ↔ soon 0 (h+2) ∧ prime (h+2) := translate_law _ _
    rw [coverage_law_helper, and_iff_right room, and_iff_right room] at r
    exact r.trans p.symm

theorem joint_law : JointLaw := by
  intro n h
  exact (coverage_law_helper n h).trans (and_congr_right fun _ => reader_law h)

theorem first_law : FirstLaw := by
  exact ⟨First.nineteen, PaceCut.first_law⟩

theorem empty_law : EmptyLaw := by
  have v : seen 2 := PaceCut.empty_law.2.2
  refine ⟨?_, v, (joint_law 0 2).mpr ⟨by unfold soon; decide,v⟩⟩
  rintro ⟨r,f,hr,hf,_,hh⟩
  omega

theorem seventeen_law : SeventeenLaw := by
  have v : seen 17 := (pace_prime (h:=17) (by decide)).mpr (by unfold prime; decide)
  refine ⟨v, (reader_law 17).mpr v, ?_⟩
  exact First.seventeen

theorem six_law : SixLaw := by
  unfold SixLaw both ready quiet twins deny
  decide +kernel

theorem later_law : LaterLaw := by
  refine ⟨(translate_law 16 23).mpr ⟨?_,?_⟩, ?_⟩
  · unfold soon; decide
  · unfold prime; decide
  · intro f
    exact (by decide : ¬23 ≤ 19) (f.2 19 First.nineteen.1)

/- The same separation at all composite lengths past four. -/

def shifted (d i : Nat) := decide (i = 0 ∨ i = 1 ∨ (d < i ∧ i%d = 0))
def doubled (m i : Nat) := decide (i%m ≤ 1)

theorem hold (w : History) {l b : Nat} (le : l ≤ b)
    (off : ∀ i, l < i → i ≤ b → w i = false) : record w b = record w l := by
  induction b with
  | zero => rw [show l=0 by omega]
  | succ b ih =>
    by_cases h : l = b+1
    · rw [h]
    have recB := ih (by omega) (fun i s t => off i s (by omega))
    rw [record, off (b+1) (by omega) le_rfl]
    exact recB

theorem fire (w : History) {i : Nat} (hi : 0 < i) (lit : w i = true) :
    record w i = ((record w (i-1)).1+1,i) := by
  cases i with
  | zero => omega
  | succ t => simp [record,lit]

theorem within_block {i b d : Nat} (l : b*d ≤ i) (u : i < (b+1)*d) :
    i%d = i - b*d := by
  rw [Nat.add_mul, one_mul] at u
  have e : (i-b*d) + b*d = i := by omega
  simpa only [e] using (Nat.add_mul_mod_self_right (i-b*d) b d).trans
    (Nat.mod_eq_of_lt (show i-b*d < d by omega))

theorem shifted_off {d i : Nat} (_hd : 2 ≤ d) (hi : 1 < i) (hu : i < 2*d) :
    shifted d i = false := by
  by_cases l : d < i
  · have m := within_block (b:=1) (d:=d) (i:=i) (by omega) hu
    simp only [shifted,decide_eq_false_iff_not]
    omega
  · simp only [shifted,decide_eq_false_iff_not]
    omega

theorem shifted_end {d : Nat} (hd : 2 ≤ d) (j : Nat) :
    record (shifted d) ((j+2)*d) = (j+2,(j+2)*d) := by
  have lit (b : Nat) : shifted d ((b+2)*d) = true := by
    simp only [shifted,decide_eq_true_eq]
    exact Or.inr (Or.inr ⟨by rw [Nat.add_mul]; omega, Nat.mul_mod_left _ _⟩)
  induction j with
  | zero =>
    rw [fire _ (by omega) (lit 0)]
    rw [hold (l:=1) _ (by omega) (fun i l u => shifted_off hd l (by omega))]
    simp [record,shifted]
  | succ j ih =>
    have e : (j+1+2)*d = (j+2)*d + d := by ring
    rw [fire _ (by omega) (lit (j+1))]
    have dark (i : Nat) (l : (j+2)*d < i) (u : i ≤ (j+1+2)*d-1) : shifted d i=false := by
      have m := within_block l.le (show i<(j+2+1)*d by rw [Nat.add_mul,one_mul]; omega)
      have h : d < (j+2)*d := by rw [Nat.add_mul]; omega
      simp only [shifted,decide_eq_false_iff_not]
      omega
    rw [hold _ (by omega) dark, ih]

theorem shifted_ready {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    ready ((k+3)*d) (shifted d) ∧ quiet ((k+3)*d) (shifted d) := by
  have e : (k+3)*d = (k+2)*d + d := by ring
  have lo : (k+2)*2 ≤ (k+2)*d := Nat.mul_le_mul_left _ hd
  have dark (i : Nat) (l : (k+2)*d < i) (u : i ≤ (k+3)*d-1) : shifted d i=false := by
    have m := within_block l.le (show i<(k+2+1)*d by rw [Nat.add_mul,one_mul]; omega)
    simp only [shifted,decide_eq_false_iff_not]
    omega
  unfold ready quiet
  rw [hold _ (by omega) dark, shifted_end hd]
  dsimp only
  exact ⟨⟨by simp [shifted], by omega, by omega, by omega, by omega,
    ⟨⟨2,by omega⟩,shifted_off (i:=2) hd (by decide) (by omega)⟩⟩, by ring⟩

theorem shifted_free {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    ¬ twins ((k+3)*d) (shifted d) := by
  let h := (k+3)*d
  have hh : 3*d ≤ h := by unfold h; rw [Nat.add_mul]; omega
  rintro ⟨s,hs,turn⟩
  have u : s.val < h := s.isLt
  have a : shifted d ((s.val+0)%h) = shifted d 0 := turn ⟨0,by omega⟩
  have b : shifted d ((s.val+1)%h) = shifted d 1 := turn ⟨1,by omega⟩
  rw [Nat.add_zero,Nat.mod_eq_of_lt u,show shifted d 0 = true by simp [shifted]] at a
  rw [show shifted d 1 = true by simp [shifted]] at b
  have z : shifted d 2 = false := shifted_off hd (by decide) (by omega)
  by_cases one : s.val=1
  · rw [one,Nat.mod_eq_of_lt (by omega),z] at b
    contradiction
  have t : s.val%d=0 := by simp only [shifted,decide_eq_true_eq] at a; omega
  have w : (s.val+1)%d=1 := by
    rw [Nat.add_mod,t, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have high : s.val+1<h := by
    have q : h%d=0 := Nat.mul_mod_left _ _
    by_contra late
    rw [show s.val+1=h by omega,q] at w
    contradiction
  rw [Nat.mod_eq_of_lt high] at b
  simp only [shifted,decide_eq_true_eq] at b
  omega

theorem doubled_tail {m : Nat} (hm : 3 ≤ m) (j : Nat) :
    record (doubled m) ((j+1)*m-1) = record (doubled m) (j*m+1) := by
  have e : (j+1)*m = j*m+m := Nat.succ_mul j m
  apply hold _ (by omega)
  intro i l u
  have b := within_block (show j*m ≤ i by omega) (show i < (j+1)*m by omega)
  simp only [doubled,decide_eq_false_iff_not]
  omega

theorem doubled_end {m : Nat} (hm : 3 ≤ m) (j : Nat) :
    record (doubled m) (j*m+1) = (2*j+1,j*m+1) := by
  induction j with
  | zero => simp [record,doubled,Nat.mod_eq_of_lt (show 1<m by omega)]
  | succ j ih =>
    have e : (j+1)*m = j*m+m := Nat.succ_mul j m
    have lit : doubled m ((j+1)*m) = true := by simp [doubled]
    have lit' : doubled m ((j+1)*m+1) = true := by
      simp only [doubled,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (show 1<m by omega)]
      decide
    rw [fire _ (by omega) lit',Nat.add_sub_cancel, fire _ (by omega) lit,
      doubled_tail hm j, ih]
    dsimp only
    congr 1

theorem doubled_ready {m : Nat} (hm : 3 ≤ m) (k : Nat) :
    ready (m*(k+2)) (doubled m) ∧ ¬ quiet (m*(k+2)) (doubled m) := by
  have lo : (k+1)*3 ≤ (k+1)*m := Nat.mul_le_mul_left _ hm
  have e : (k+2)*m = (k+1)*m + m := Nat.succ_mul _ _
  unfold ready quiet
  rw [Nat.mul_comm m (k+2), doubled_tail hm (k+1), doubled_end hm]
  dsimp only
  refine ⟨⟨by simp [doubled], by omega, by omega, by omega, by omega,
    ⟨⟨2,by omega⟩,?_⟩⟩, ?_⟩
  · change doubled m 2 = false
    simp [doubled,Nat.mod_eq_of_lt (show 2<m by omega)]
  · intro bad
    nlinarith [Nat.mul_le_mul_left (k+2) hm]

theorem doubled_period {m : Nat} (hm : 3 ≤ m) (k : Nat) :
    twins (m*(k+2)) (doubled m) := by
  have h : m < m*(k+2) := by rw [Nat.mul_add]; omega
  refine ⟨⟨m,h⟩, hm.trans' (by decide), ?_⟩
  intro i
  change doubled m ((m + i.val) % (m*(k+2))) = doubled m i.val
  unfold doubled
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m (k+2)), Nat.add_mod_left]

theorem sizes {h : Nat} (big : large h) (splitH : composite h) :
    ∃ m d, 3 ≤ m ∧ 2 ≤ d ∧ h=m*d := by
  obtain ⟨b,c,hb,hc,e⟩ := splitH
  change 2 ≤ b at hb
  change 2 ≤ c at hc
  change h = b*c at e
  change 4 < h at big
  by_cases b3 : 3 ≤ b
  · exact ⟨b,c,b3,hc,e⟩
  · have high : 3 ≤ c := by nlinarith
    exact ⟨c,b,high,hb,e.trans (Nat.mul_comm _ _)⟩

theorem four_case {w : History} (R : ready 4 w) : quiet 4 w ↔ twins 4 w := by
  obtain ⟨lit,lo,le,lt,space,i,off⟩ := R
  have q : quiet 4 w ↔ w 1=false ∧ w 2=true ∧ w 3=false := by
    change 0 < (record w 3).1 at lo
    cases a : w 1 <;> cases b : w 2 <;> cases c : w 3 <;>
      simp [quiet,record,a,b,c] at lo space ⊢
  rw [q]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨2,by decide,?_⟩
    intro j
    fin_cases j <;> norm_num [lit,a,b,c]
  · rintro ⟨d,pos,turn⟩
    have u := turn 0
    have v := turn 1
    have z := turn 2
    have t := turn 3
    have gap : ¬ (w 1=true ∧ w 2=true ∧ w 3=true) := by
      rintro ⟨a,b,c⟩
      fin_cases i <;> simp [lit,a,b,c] at off
    fin_cases d <;> norm_num [lit] at u v z t pos
    all_goals grind

theorem large_factor {h : Nat} (f : composite h) (ne : h≠4) : large h := by
  obtain ⟨m,d,hm,hd,eq⟩ := f
  change 2 ≤ m at hm
  change 2 ≤ d at hd
  change h = m*d at eq
  change 4 < h
  have := Nat.mul_le_mul hm hd
  omega

theorem tie_blocks {w : History} {h : Nat} (r : ready h w) (q : quiet h w) : composite h := by
  apply (PaceCut.repeat_law h).mp
  obtain ⟨_,a,b,c,d,_⟩ := r
  intro v
  exact v _ _ c (b.trans_lt c) a b d q

theorem twins_block {w : History} {h : Nat} (r : ready h w) (t : twins h w) : composite h := by
  obtain ⟨lit,_,_,_,_,u,off⟩ := r
  obtain ⟨s,hs,eq⟩ := t
  have : NeZero h := ⟨by have := s.isLt; omega⟩
  apply (PaceCut.repeat_law h).mp
  intro v
  have ok := (reader_law h).mpr v
  have F : ∃ F : RingJob.Word h → Fin h, RingJob.correct F := by
    change reader h at ok
    cases h with
    | zero => exact False.elim ((NeZero.ne 0) rfl)
    | succ n => exact ok
  let a : RingJob.Word h := fun i => w i.val
  have m : RingJob.marked a := ⟨lit,u,off⟩
  have z : RingJob.move a s = a := by
    funext i
    change w (s+i).val = w i.val
    exact (Fin.val_add s i).symm ▸ eq i
  have e := (Selection.selector_iff h).mp F a m s z
  rw [e,Fin.val_zero] at hs
  omega

theorem clock_only_law : ClockOnlyLaw := by
  intro h
  constructor
  · rintro ⟨w,a,q,n⟩
    have f := tie_blocks a q
    exact ⟨large_factor f (by rintro rfl; exact n ((four_case a).mp q)), f⟩
  · rintro ⟨b,f⟩
    obtain ⟨m,d,hm,hd,e⟩ := sizes b f
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
    rw [e,hk,Nat.add_comm 3]
    exact ⟨shifted d,(shifted_ready hd k).1,(shifted_ready hd k).2,shifted_free hd k⟩

theorem ring_only_law : RingOnlyLaw := by
  intro h
  constructor
  · rintro ⟨w,a,n,t⟩
    have f := twins_block a t
    exact ⟨large_factor f (by rintro rfl; exact n ((four_case a).mpr t)), f⟩
  · rintro ⟨b,f⟩
    obtain ⟨m,d,hm,hd,e⟩ := sizes b f
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
    rw [e,hk,Nat.add_comm 2]
    exact ⟨doubled m,(doubled_ready hm k).1,(doubled_ready hm k).2,doubled_period hm k⟩

end TwoReaders
