import PairsTable

namespace PrivateRow
open Candidates Inspect LocalTalk SmallMessages ColorCover Panel Barriers ThreeAnswers Atlas PairsTable
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


-- A collector is even allowed to inspect one complete local record.
def Enough (u : Nat) (w a b c : Seat) (f g h : Nat → Bool) :=
  ∀ t s, t∈choices u none → s∈choices u none → ∀ xs ys,
    xs.Perm (rows t) → ys.Perm (rows s) →
    atSeat w xs=atSeat w ys →
    f (atSeat a xs)=f (atSeat a ys) → g (atSeat b xs)=g (atSeat b ys) →
    h (atSeat c xs)=h (atSeat c ys) → t=s

theorem slots_law (w a b c : Seat) (ok : active w a b c=true) :
    ∃ slots, slots.Perm four ∧ atSeat w slots=0 ∧ atSeat a slots=1 ∧
      (atSeat b slots,atSeat c slots)∈patterns := by
  have mem (j : Seat) : j∈seats := by cases j <;> simp [seats]
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp PairsTable.seat_law w (mem w)) a (mem a)) b (mem b)) c (mem c)
  simp only [seatTest,ok,Bool.not_true,Bool.false_or] at t
  obtain ⟨s,_,p⟩ := List.any_eq_true.mp t
  simp only [Bool.and_eq_true,beq_iff_eq] at p
  exact ⟨s,rearr_law _ _ p.1.1,p.1.2,p.2.1,by simpa using p.2.2⟩

theorem lift_law {u : Nat} {t : Nat → Code} {r : Nat → Nat}
    (G : Fan u t r) (w a b c : Seat) (f g h : Nat → Bool)
    (ok : Enough u w a b c f g h) (slots : List Nat)
    (p : slots.Perm four) (z : atSeat w slots=0) (e : atSeat a slots=1) :
    Separates (atSeat b slots) (atSeat c slots) (fun x=>f (r x)) (fun x=>g (r x)) (fun x=>h (r x)) := by
  let recs (i : Nat) := Panel.place r (world i).2 slots
  have real (i : Nat) (hi : i<120) :
      t (head i)∈choices u none ∧ (recs i).Perm (rows (t (head i))) := by
    obtain ⟨m,l⟩ := world_law _ hi
    obtain ⟨i0,j,_⟩ := G _ m
    have len : (world i).2.length=4 :=
      (List.length_map (f:=r)).symm.trans
        (((l.map r).trans j).length_eq.trans (lengths_law _ ((choices_law _ _ _).mp i0).1))
    exact ⟨i0,(Panel.place_law r _ _ len p).trans ((l.map r).trans j)⟩
  intro i j hi hj first fa gb hc
  obtain ⟨m1,xs⟩ := real i hi
  obtain ⟨m2,ys⟩ := real j hj
  apply (G _ (world_law i hi).1).2.2 _ (world_law j hj).1
  apply ok _ _ m1 m2 _ _ xs ys
  all_goals simp only [recs,Panel.seat_law r _ slots p] 
  · rw [z]; exact congrArg r first
  · rw [e]; exact fa
  · exact gb
  · exact hc

theorem obstruction_law (u : Nat) (h5 : multiplicity u=5)
    (w a b c : Seat) (ac : active w a b c=true) (f g h : Nat → Bool) :
    ¬Enough u w a b c f g h := by
  intro ok
  obtain ⟨slots,s,z,e,ab⟩ := slots_law w a b c ac
  obtain ⟨painted,checked⟩ := Bool.and_eq_true_iff.mp start_law
  obtain ⟨m,i,d,F⟩ := paints_law (starts.map Prod.fst) (fun x=>f (edge u x)) painted
  obtain ⟨⟨m',n,v,r⟩,ii,eq⟩ := List.mem_map.mp i
  change m'=m at eq
  subst m'
  obtain ⟨ren,mono⟩ := Stops.mapped_law n m v r (List.all_eq_true.mp checked _ ii) _ _ F
  have fan := relabel_law (chart_law u h5) v r ren
  have good := PrivateRow.lift_law fan w a b c f g h ok slots s z e
  obtain ⟨⟨n',rs⟩,ir,ih⟩ := List.any_eq_true.mp (List.all_eq_true.mp join_law _ ii)
  have en : n'=n := beq_iff_eq.mp ih
  subst n'
  obtain ⟨all,hit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table_law _ ir)
  obtain ⟨⟨k,l,ts⟩,it,pp⟩ := List.any_eq_true.mp (List.all_eq_true.mp hit _ ab)
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp pp
  have ek : k=atSeat b slots := beq_iff_eq.mp x
  have el : l=atSeat c slots := beq_iff_eq.mp y
  subst k; subst l
  obtain ⟨t,q⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ it)
  exact triangle_law n _ _ ts _ _ _ d mono t q good
end PrivateRow
