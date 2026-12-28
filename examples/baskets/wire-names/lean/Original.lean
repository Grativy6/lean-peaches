import NoSilent
open WireFrame FindPins
namespace Original
set_option maxHeartbeats 10000000

def bits (r : Seq) (i : Nat) := r.foldr (fun m q => bit m i + 2*q) 0
def howMany (m : Nat) := ((List.range 11).filter fun i => bit m i == 1).length

theorem five_each {m : Nat} (h : m∈Layouts.winners) : howMany m = 5 := by
  have e : Layouts.winners.all (fun x => howMany x == 5)=true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp e m h)

theorem finite_law (r : Seq) (i : Nat) : bits r i < 2^r.length := by
  induction r with
  | nil => exact Nat.zero_lt_one
  | cons m r ih =>
    have t : bit m i < 2 := Nat.mod_lt _ (by decide)
    rw [List.length_cons,Nat.pow_succ]
    change bit m i+2*bits r i<_
    omega

theorem head_law (m i v : Nat) : bit (bit m i+2*v) 0 = bit m i := by
  have t : bit m i < 2 := Nat.mod_lt _ (by decide)
  change ((bit m i+2*v)/2^0)%2 = _
  rw [Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t]

theorem tail_law (m i v j : Nat) : bit (bit m i+2*v) (j+1) = bit v j := by
  have t : bit m i < 2 := Nat.mod_lt _ (by decide)
  change ((bit m i+2*v)/2^(j+1))%2 = _
  rw [Nat.pow_succ, Nat.mul_comm (2^j) 2, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt t, Nat.zero_add]
  rfl

theorem weight_law (r : Seq) (h : ∀ m∈r, m∈Layouts.winners) (j : Nat) (a : j<r.length) :
    seen (signatures r) j=5 := by
  induction r generalizing j with
  | nil => simp at a
  | cons m r ih =>
    change seen ((List.range 11).map (bits (m::r))) j=5
    rw [seen,List.filter_map,List.length_map]
    cases j with
    | zero =>
      change ((List.range 11).filter (fun i => bit (bit m i + 2*bits r i) 0 == 1)).length=5
      simp only [head_law]
      exact five_each (h m List.mem_cons_self)
    | succ j =>
      have g := ih (fun z u => h z (List.mem_cons_of_mem _ u)) j (Nat.lt_of_succ_lt_succ a)
      change seen ((List.range 11).map (bits r)) j=5 at g
      rw [seen,List.filter_map,List.length_map] at g
      change ((List.range 11).filter (fun i => bit (bit m i + 2*bits r i) (j+1) == 1)).length=5
      simp only [tail_law]
      exact g

theorem totals (q r : Seq) (m : Nat) :
    (q.map (seen (m::r))).sum = (q.filter fun i => bit m i == 1).length + (q.map (seen r)).sum := by
  induction q with
  | nil => rfl
  | cons i q h =>
    have e : seen (m::r) i = (if bit m i == 1 then 1 else 0) + seen r i := by
      rw [seen,List.filter_cons]
      split <;> simp [seen,Nat.add_comm]
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,e,h,List.filter_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem sum_law (r : Seq) (h : ∀ m∈r, m∈Layouts.winners) :
    (counts r).sum=5*r.length := by
  induction r with
  | nil => rfl
  | cons m r ih =>
    have v := ih (fun z u => h z (List.mem_cons_of_mem _ u))
    unfold counts at v ⊢
    rw [totals,List.length_cons]
    have e := five_each (h m List.mem_cons_self)
    unfold howMany at e
    omega

theorem exact_inputs (r : Seq) (h : roster r) :
   (Indexed r ↔ (signatures r).Nodup) ∧
   (Scrambled r ↔ (signatures r).Nodup ∧ Rigid r.length (signatures r)) ∧
   (Counted r ↔ (counts r).Nodup) := by
  have e : Indexed r ↔ (signatures r).Nodup := by
    refine ⟨fun g => g.2.2.1,fun w => ⟨h,by simp [signatures],w,?_,weight_law r h.2⟩⟩
    intro m g
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp g
    exact finite_law r i
  refine ⟨e,by rw [Scrambled,e],fun g => g.2.2.1,fun w => ⟨h,by simp [counts],w,?_,sum_law r h.2⟩⟩
  intro m g
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp g
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)
end Original
