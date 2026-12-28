import Atlas

namespace Stops
open Candidates Inspect SmallMessages LocalTalk ColorCover Panel Barriers Atlas
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


-- The two reductions only rename the seats and the five candidate teams.
theorem seats_law (a b c d : Seat) :
    ∃ slots r, slots.Perm four ∧ r∈routes ∧ atSeat a slots=0 ∧
      atSeat b slots=r.1 ∧ atSeat c slots=r.2.1 ∧ atSeat d slots=r.2.2.1 := by
  have mem (j : Seat) : j∈seats := by cases j <;> simp [seats]
  have f := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp seat_table_law a (mem a)) b (mem b)) c (mem c)) d (mem d)
  obtain ⟨s,_,g⟩ := List.any_eq_true.mp f
  obtain ⟨ok,i⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨r,j,h⟩ := List.any_eq_true.mp i
  simp only [align,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨s,r,rearr_law _ _ ok,j,h.1.1,h.1.2,h.2.1,h.2.2⟩

theorem mapped_law (a b : Nat) (v e : List Nat) (h : carries (b,a,v,e)=true)
    (f : Nat → Bool) (s : Bool) (m : Mono f b s) :
    relabel v e=true ∧ Mono (fun i => f (item e i)) a s := by
  simp only [carries,Bool.and_eq_true] at h
  refine ⟨h.1.2,?_⟩
  intro i x
  have p : (2^10-1 : Nat).testBit i=true := by
    have eq : a &&& 1023 = a := beq_iff_eq.mp h.1.1
    have y := congrArg (fun n : Nat => n.testBit i) eq
    simp [x] at y
    exact y
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at p
  have z : i∈ten := List.mem_range.mpr p
  have t := List.all_eq_true.mp h.2 i z
  apply m
  simpa [x] using t

theorem lift_law {u : Nat} {g : Nat → Code} {r : Nat → Nat} (G : Fan u g r)
    (p : Plan) (ok : LocalExact u p) (a b c d : Seat) (q : Follows [a,b,c,d] p)
    (slots : List Nat) (s : slots.Perm four) (i : Nat) (hi : i<120) :
    play p (r (see i (atSeat a slots))) (r (see i (atSeat b slots)))
      (r (see i (atSeat c slots))) (r (see i (atSeat d slots))) = g (head i) := by
  obtain ⟨m,z⟩ := world_law _ hi
  obtain ⟨t,j,_⟩ := G _ m
  have size : (world i).2.length=4 :=
    (List.length_map (f:=r)).symm.trans
      (((z.map r).trans j).length_eq.trans (lengths_law _ ((choices_law _ _ _).mp t).1))
  have perm := (Panel.place_law r _ _ size s).trans ((z.map r).trans j)
  have v := (play_law p _ _ _ _ _ q).trans (ok _ t _ perm)
  simp only [seat_law r _ slots s] at v
  exact v

theorem impossible_law (u : Nat) (h : multiplicity u=5)
    (p : Plan) (a b c d : Seat) (q : Follows [a,b,c,d] p) (ok : LocalExact u p) : False := by
  obtain ⟨slots,⟨j,k,l,ws⟩,s,t,ea,eb,ec,ed⟩ := seats_law a b c d
  change atSeat b slots=j at eb
  change atSeat c slots=k at ec
  change atSeat d slots=l at ed
  have start : begins (shapes j)=true := by
    unfold shapes
    split
    · exact starts_law.1
    · exact starts_law.2
  obtain ⟨painted,checked⟩ := Bool.and_eq_true_iff.mp start
  obtain ⟨m,i,z,one⟩ := paints_law ((shapes j).map Prod.fst) (fun x => probe p (edge u x)) painted
  obtain ⟨⟨m',n,v,e⟩,ii,eq⟩ := List.mem_map.mp i
  change m'=m at eq
  subst m'
  obtain ⟨rename,mono⟩ := mapped_law n m v e (List.all_eq_true.mp checked _ ii) _ _ one
  have F := relabel_law (chart_law u h) v e rename
  have h0 := List.all_eq_true.mp joined_law _ t
  have j0 := List.all_eq_true.mp h0 (m,n,v,e) ii
  obtain ⟨⟨n',fs⟩,kk,e0⟩ := List.any_eq_true.mp j0
  have e1 : n'=n := beq_iff_eq.mp e0
  subst n'
  have w := List.all_eq_true.mp (List.all_eq_true.mp ends_law _ t) (n,fs) kk
  refine obstruction_law F p j k l ?_ n fs w z mono
  intro x hx
  have y := lift_law F p ok a b c d q slots s x hx
  rwa [ea,eb,ec,ed] at y

theorem lower_law (u : Nat) (h : multiplicity u=5) (p : Plan) (js : List Seat)
    (q : Follows js p) (ok : LocalExact u p) : 5≤js.length := by
  by_cases small : js.length ≤ 4
  · let extra := List.replicate (4-js.length) Seat.A
    have v := pad_law p js extra q
    have n : (js++extra).length=4 := by simp [extra]; omega
    generalize js++extra=ss at v n
    rcases ss with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨x,xs⟩⟩⟩⟩⟩
    all_goals try simp at n
    exact False.elim (impossible_law u h p a b c d v ok)
  omega
end Stops
