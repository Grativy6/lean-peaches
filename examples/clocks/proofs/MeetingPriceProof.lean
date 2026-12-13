import MeetingPrice
import CollatzMarks.First158.Verdict
import CleanPeaches.Translation.Permits

/-! The portable reader only knows the rise. Its time and price
are taken from the checked family. If it cannot name a first time,
both of its stated bounds still have proofs. -/
namespace MeetingPriceProof
open CollatzMarks ClockGap Side
open CleanPeaches.CorpusReceipt CleanPeaches.Layer
open MeetingPrice
variable {r t k s d : ℕ}

theorem same (f m z : ℕ) : seek f m z=findTime f m z := by
  induction f generalizing m z with
  | zero => rfl
  | succ f ih => simp only [seek,findTime,ih]

theorem detector (r : ℕ) : raw r=locate r := by
  rw [raw,same,locate,width,difference,show 2*r+2-1=2*r+1 by omega]

theorem visible (r s : ℕ) :
    alignment r=some s ↔ 0<s ∧ s<width r ∧ locate r=some (r+s) := by
  simp only [alignment,detector,width,Option.bind_eq_bind]
  cases h : locate r with
  | none => simp
  | some j =>
    simp only [Option.bind_some]
    split <;> simp <;> omega

theorem signal (r : ℕ) :
    near r=true ↔ ∃ s≤12, alignment r=some s := by
  unfold near
  cases alignment r <;> simp

def record (r : ℕ) := (time r).map fun i => (i, price (near r))

set_option maxHeartbeats 3000000 in
private theorem initial (long : 3≤r) (small : r≤27) : record r=quoteRow r := by
  unfold record time near alignment
  rw [detector,six long (by omega)]
  interval_cases r <;> decide +kernel

theorem correct (long : 3≤r) : record r=quoteRow r := by
  by_cases small : r≤27
  · exact initial long small
  have none := (rest long).mpr (by omega)
  obtain ⟨t,pick⟩ := choose_both r 0
  have no : ¬near r=true := by
    rw [signal]
    rintro ⟨u,le,go⟩
    obtain ⟨start,_,found⟩ := (visible ..).mp go
    exact le.not_gt (silence pick long none found start)
  simp [record,time,no,none,show r≠12 by omega,show ¬r≤20 by omega]

theorem verdict (long : 3≤r) (pick : selected r k t) (hit : time r=some s) :
    (∀ h, By t 6 h ↔ whenAt r s≤h) ∧
    (∀ a, By t a (whenAt r s) ↔ price (near r)≤a) := by
  apply quoted pick
  rw [←correct long,record,hit];rfl

theorem range (long : 3≤r) (pick : selected r k t) (no : time r=none) :
    ¬By t 6 (whenAt r (MeetingPrice.delay r)) ∧ By t 6 (whenAt r (witness r)) := by
  have empty : quoteRow r=none := by rw [←correct long,record,no];rfl
  have a := forget pick
  have bound : ¬By t 6 (whenAt r (lower r 0)) := excluded a long
  have last := later pick long empty
  have direct : By t 6 (whenAt r (upper r)) :=
    earlier_price (by decide : 0≤6) (included pick long)
  constructor
  · unfold MeetingPrice.delay
    rcases le_total (2*((r-8)/6)) 12 with small|large
    · rwa [max_eq_left small]
    rw [max_eq_right large]
    rw [show lower r 0=2*((r-8)/6) by unfold lower;omega] at bound
    exact bound
  unfold witness
  cases eq : alignment r with
  | none => simpa [upper] using direct
  | some s =>
    obtain ⟨pos,le,tag⟩ := (visible ..).mp eq
    have add := accepted pick long pos le tag
    change By t 6 (whenAt r (min (upper r) s))
    rcases le_total (upper r) s with early|late
    · rwa [min_eq_left early]
    rwa [min_eq_right late]

theorem identifies (long : 3≤r) (pick : selected r k t) (le : s<width r) (pos : 0<s) :
    alignment r=some s ↔ fresh (home t) (visitor t) (whenAt r s) := by
  rw [visible,←reports pick long pos le,and_iff_right pos,and_iff_right le]

theorem displayed {a : ℕ} (long : 3≤r) (pick : selected r k t)
    (hit : displayedRow r=some (s,a)) :
    (∀ h, By t 6 h ↔ whenAt r s≤h) ∧ (∀ d, By t d (whenAt r s) ↔ a≤d) := by
  rw [displayedRow] at hit
  split at hit
  · next e =>
    subst r
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    exact First158.selected_first pick
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hit
  obtain ⟨x,found,rfl,rfl⟩ := hit
  exact verdict long pick found

theorem unpriced (long : 3≤r) (pick : selected r k t) (empty : displayedRow r=none) :
    ¬By t 6 (whenAt r (MeetingPrice.delay r)) ∧ By t 6 (whenAt r (witness r)) := by
  rw [displayedRow] at empty
  split at empty
  · contradiction
  exact range long pick (by simpa using empty)

#print axioms MeetingPriceProof.displayed
#print axioms MeetingPriceProof.unpriced

/-- Keep the number of halvings from the top. The sender discloses
neither the rise nor the actual starting number. -/
abbrev Row := {r : ℕ // 3≤r ∧ (time r).isSome}
def elapsed (x : Row) := (time x).getD 0
def mark (x : Row) := near x
def paid (x : Row) := price (near x)
def free (x : Row) := paid x=0
def twelve : Row := ⟨12,by decide +kernel⟩
def fifteen : Row := ⟨15,by decide +kernel⟩

theorem open_at_seven : OpenAt elapsed (fun _ => ()) free twelve := by
  have yes : free twelve := by unfold free;decide +kernel
  have no : ¬free fifteen := by unfold free;decide +kernel
  have left : elapsed twelve=7 := by decide +kernel
  have right : elapsed fifteen=7 := by decide +kernel
  exact ⟨fun ok => no (ok fifteen (right.trans left.symm) rfl),
    fun bad => bad twelve rfl rfl yes⟩

theorem one_bit : Decodes elapsed paid mark := by
  apply (decodes_iff ..).mpr
  exact fun _ _ _ eq => congrArg MeetingPrice.price eq

theorem reason (x : Row) (pick : selected x.val k t) :
    (mark x=true ↔ fresh (home t) (visitor t) (whenAt x.val (elapsed x))) ∧
    (∀ a, By t a (whenAt x.val (elapsed x)) ↔ paid x≤a) := by
  have h : time x.val=some (elapsed x) := by
    have live := x.property.2
    unfold elapsed
    cases e : time x.val <;> simp_all
  have q : quoteRow x.val=some (elapsed x, paid x) := by
    rw [←correct x.property.1,record,h]; rfl
  obtain ⟨_,go⟩ := explains pick q
  rw [←go]
  refine ⟨?_,(quoted pick q).2⟩
  unfold paid mark MeetingPrice.price
  cases near x.val <;> decide

#print axioms MeetingPriceProof.reason
#print axioms MeetingPriceProof.range
#print axioms MeetingPriceProof.open_at_seven
#print axioms MeetingPriceProof.one_bit
end MeetingPriceProof
