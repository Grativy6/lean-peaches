import PrivateRow

namespace QuestionSheets
open Candidates Inspect LocalTalk SmallMessages PairsTable PrivateRow
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


open LocalTalk.Seat
abbrev Query := Seat × (Nat → Bool)
def ask (xs : List Nat) (q : Query) := q.2 (atSeat q.1 xs)
def replies (qs : List Query) (xs : List Nat) := qs.map (ask xs)
def outside (w : Seat) (qs : List Query) :=
  qs.filter (fun q => idOf w != idOf q.1)
def spare (w : Seat) : Query :=
  (match w with | A => B | _ => A, fun _ => false)

theorem count_law (qs : List Query) :
    (outside A qs).length + (outside B qs).length +
    (outside C qs).length + (outside D qs).length = 3 * qs.length := by
  induction qs with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨j,f⟩ := t
    unfold outside at *
    cases j <;> simp only [List.filter_cons,List.length_cons] <;>
      simp [idOf,atSeat,Panel.four] at * <;> omega

theorem short_law (qs : List Query) (n : qs.length ≤ 5) :
    ∃ w, (outside w qs).length ≤ 3 := by
  have t := count_law qs
  by_cases a : (outside A qs).length ≤ 3
  · exact ⟨A,a⟩
  by_cases b : (outside B qs).length ≤ 3
  · exact ⟨B,b⟩
  by_cases c : (outside C qs).length ≤ 3
  · exact ⟨C,c⟩
  exact ⟨D,by omega⟩

theorem drop_law (w : Seat) (qs : List Query) (xs ys : List Nat)
    (h : atSeat w xs = atSeat w ys)
    (e : replies (outside w qs) xs = replies (outside w qs) ys) :
    replies qs xs = replies qs ys := by
  induction qs with
  | nil => rfl
  | cons t ts ih =>
    simp only [replies,outside,List.filter_cons] at e
    split at e
    · have v := List.cons.inj e
      simp only [replies,List.map_cons,List.cons.injEq]
      exact ⟨v.1,ih v.2⟩
    · rename_i b
      have q : t.1=w := by
        cases w <;> cases a : t.1 <;> simp [a,idOf,atSeat,Panel.four] at b ⊢
      simp only [replies,List.map_cons,List.cons.injEq]
      exact ⟨by unfold ask; rw [q,h],ih e⟩

def Distinct (u : Nat) (qs : List Query) :=
  ∀ t s, t∈choices u none → s∈choices u none → ∀ xs ys,
    xs.Perm (rows t) → ys.Perm (rows s) → replies qs xs=replies qs ys → t=s

theorem lower_law (u : Nat) (h5 : multiplicity u=5) (qs : List Query)
    (exactly : Distinct u qs) : 6 ≤ qs.length := by
  by_cases n : qs.length ≤ 5
  · obtain ⟨w,i⟩ := short_law qs n
    let extra := List.replicate (3-(outside w qs).length) (spare w)
    let rest := outside w qs ++ extra
    have len : rest.length=3 := by simp [rest,extra]; omega
    have away (q : Query) (m : q∈rest) : (idOf w != idOf q.1)=true := by
      rcases List.mem_append.mp m with y|y
      · exact (List.mem_filter.mp y).2
      · have z := (List.mem_replicate.mp y).2
        subst q
        cases w <;> decide
    have reconstruct (xs ys : List Nat) (e : atSeat w xs=atSeat w ys)
        (a : replies rest xs=replies rest ys) : replies qs xs=replies qs ys := by
      apply drop_law w _ _ _ e
      unfold rest replies at a
      rw [List.map_append,List.map_append] at a
      exact (List.append_inj a (by simp)).1
    generalize rest=rs at len away reconstruct
    rcases rs with _|⟨a,_|⟨b,_|⟨c,_|⟨x,xs⟩⟩⟩⟩
    all_goals try simp at len
    have active3 : active w a.1 b.1 c.1=true := by
      unfold active
      rw [away a (by simp),away b (by simp),away c (by simp)]
      rfl
    apply False.elim
    apply obstruction_law u h5 w a.1 b.1 c.1 active3 a.2 b.2 c.2
    intro t s m j xs ys p r eq fa gb hc
    apply exactly _ _ m j xs ys p r
    apply reconstruct _ _ eq
    simp [replies,ask,fa,gb,hc]
  omega
end QuestionSheets
