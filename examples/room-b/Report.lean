import Futures
import Forked

/- A report may be taken at any later gap. The collision is required on
   supported histories. In particular the report never names a target gap.
   b is the number of dates retained IN ADDITION to the usual last date. -/
noncomputable section
namespace Report
open Pattern Flow Settlement Moving Units TwoEnds GapWord
variable {w : Rates} {b N K D : ℕ}

/-- A shared physical past, two different equal-duration suffixes,
    positive at the time of the report, with a common display. -/
def lost (w : Rates) (b N K : ℕ) :=
  ∃ p u v : Word, p.length=N ∧ (u++p).length=K ∧ (v++p).length=K ∧
    u ≠ v ∧ agrees (b+1) (u++p) (v++p) ∧
    0 < weight w (u++p) ∧ 0 < weight w (v++p)

/-- The extra condition is a positive never-changed row at the report.
    No deadline, permanent-quiet condition or final row is specified. -/
def accepts (w : Rates) (b N D : ℕ) :=
  Law w ∧ ∃ K, counted w K D ∧ 0 < w K 0 ∧ lost w b N K

theorem evidence (h : lost w b N K) :
    ∃ r, N+b+3 ≤ r ∧ r ≤ K ∧ 0 < w K r := by
  obtain ⟨p,u,v,e,i,j,d,g,q,_⟩ := h
  have len : u.length = v.length := by simpa using i.trans j.symm
  have low := (Loss.forced len d g).2.1
  rw [← latest g,max_self,e] at low
  unfold weight at q
  rw [i] at q
  exact ⟨_,by omega,(in_range _).trans_eq i,q⟩

theorem witness (p : Word) (pos : 0 < w (p.length+b+3) (p.length+b+3)) :
    lost w b p.length (p.length+b+3) := by
  have len (e) : (Loss.swap (b+1) e ++ p).length=p.length+b+3 := by
    rw [List.length_append,Futures.length]
    omega
  refine ⟨p,_,_,rfl,len true,len false,Futures.distinct _,Futures.agree _ _,?_,?_⟩
  · rwa [weight,len,Futures.end_gap]
  rwa [weight,len,Futures.end_gap]

theorem move_before (h : Law w) {r s : ℕ} (l : r≤s) : w s s ≤ w r r := by
  induction s,l using Nat.le_induction with
  | base => exact le_rfl
  | succ s le ih =>
    have q := h.nonneg (s+1) s (Nat.le_succ s)
    linarith only [q,ih,Flow.split h s s le_rfl]

theorem count_before (h : Law w) {r : ℕ} (l : r≤K) (atK : counted w K D) :
    counted w r D := by
  induction K,l using Nat.le_induction with
  | base => exact atK
  | succ s le ih =>
    apply ih
    refine ⟨atK.1,?_⟩
    intro i t
    obtain ⟨u,x⟩ := atK.2 i (by omega)
    obtain ⟨v,y⟩ := atK.2 _ le_rfl
    exact ⟨u+v,by rw [Flow.split h s i t,mul_add,x,y,Nat.cast_add]⟩

/-- Exact equivalence with a deadline premise of Quiet Vote. The left
    side only asks for an observable failure of order, at some time. -/
theorem bridge : accepts w b N D ↔ present w (N+b+2) D := by
  constructor
  · rintro ⟨law,K,count,q,h⟩
    obtain ⟨r,t,l,live⟩ := evidence h
    have a := t.trans l
    refine ⟨law,count_before law a count,q.trans_le (decreases law (Nat.zero_le _) a),?_⟩
    exact live.trans_le ((decreases law le_rfl l).trans (move_before law t))
  rintro ⟨law,count,q,last⟩
  refine ⟨law,_,count,q,?_⟩
  have h := witness (w:=w) (b:=b) (List.replicate N false) (by simpa using last)
  simpa using h

end Report
