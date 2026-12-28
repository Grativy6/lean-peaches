import ChangedNames

namespace Slips

def slot (p q r i t : Nat) :=
  if (if i%2=0 then decide (r≤t) else decide (t<q-r)) then p+i/2 else i
def front (p q r x : Nat) := slot p q r (x/q) (x%q)

variable {n p q s r i j t u : Nat} {f : Word}

theorem on_grid (p r i) (T : t<q) : front p q r (i*q+t)=slot p q r i t := by
  unfold front
  rw [Nat.add_comm,Nat.mul_comm i q,Nat.add_mul_div_left _ _ (by omega),
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt T,Nat.mod_eq_of_lt T,Nat.zero_add]

theorem slot_cases (p q r i t : Nat) : slot p q r i t=i ∨ slot p q r i t=p+i/2 := by
  unfold slot
  split <;> split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem assignment (q r t : Nat) (I : i<p) : slot p q r i t<p+(p+1)/2 := by
  have := slot_cases p q r i t
  omega

theorem same_room (R : r<q) (D : 2*(q-r)≤r) (I : i<p) (J : j<p)
    (U : u<q) (L : i*q+t<j*q+u) (E : slot p q r i t=slot p q r j u) :
    j*q+u<i*q+t+r := by
  have M : i≤j := by
    by_cases A : i≤j
    · exact A
    have H := step (show j<i by omega) q
    omega
  have S : i=j ∨ i+1=j := by
    have X := slot_cases p q r i t
    have Y := slot_cases p q r j u
    omega
  rcases S with h|h
  · subst j
    unfold slot at E
    by_cases O : i%2=0
    · simp only [O,ite_true,decide_eq_true_eq] at E
      split at E <;> split at E <;> omega
    · simp only [O,ite_false,decide_eq_true_eq] at E
      split at E <;> split at E <;> omega
  · subst j
    rw [Nat.succ_mul]
    have G : r≤t ∧ u<q-r := by
      unfold slot at E
      by_cases O : i%2=0
      · have O' : (i+1)%2≠0 := by omega
        simp only [O,O',ite_true,ite_false,decide_eq_true_eq] at E
        split at E <;> split at E <;> omega
      · have O' : (i+1)%2=0 := by omega
        simp only [O,O',ite_true,ite_false,decide_eq_true_eq] at E
        split at E <;> split at E <;> omega
    omega

theorem add_tail (Q : r≤q) (H : narrow n r f) :
    early n q f ∧ complete n f (tail r) := by
  constructor
  · apply (early_iff _ _ _).mpr
    intro i j I J L E
    have := H _ _ I J L E
    omega
  · apply (complete_iff _ _ _).mpr
    intro i j I J E M
    rcases Nat.lt_trichotomy i j with O|O|O
    · exact False.elim ((Nat.not_le_of_lt (H _ _ I J O E)) (far (q:=r) O M))
    · exact O
    · exact False.elim ((Nat.not_le_of_lt (H _ _ J I O E.symm)) (far (q:=r) O M.symm))

theorem ready (p : Nat) (R : r<q) (D : 2*(q-r)≤r) :
    works (p*q) q (p+(p+1)/2) r (front p q r) (tail r) := by
  have P : 0<q := by omega
  have B : 0<r := by omega
  refine ⟨fun x X => assignment q r (x%q) ((Nat.div_lt_iff_lt_mul P).mpr X),
    fun _ _ => Nat.mod_lt _ B, add_tail (Nat.le_of_lt R) ?_⟩
  intro x y X Y L E
  have A : x/q*q+x%q=x := by rw [Nat.add_comm,Nat.mul_comm];exact Nat.mod_add_div _ _
  have C : y/q*q+y%q=y := by rw [Nat.add_comm,Nat.mul_comm];exact Nat.mod_add_div _ _
  have V := same_room R D ((Nat.div_lt_iff_lt_mul P).mpr X) ((Nat.div_lt_iff_lt_mul P).mpr Y)
    (Nat.mod_lt y P) (t:=x%q) (by omega) E
  omega

theorem charge (R : r<q) (D : 2*(q-r)≤r) (I : i<p) : fee q (front p q r) i=q-r := by
  have L := local_cap (ready p R D) I
  let start := if i%2=0 then 0 else q-r
  let seq := (List.range r).map (fun j => start+j)
  have K : seq ⊆ keep q (front p q r) i := by
    intro t H
    obtain ⟨j,J,rfl⟩ := List.mem_map.mp H
    have T := List.mem_range.mp J
    have O : start+j<q := by unfold start;split <;> omega
    apply member.mpr
    refine ⟨O,?_⟩
    rw [on_grid _ _ _ O]
    unfold slot start
    by_cases Y : i%2=0
    · simp [Y,Nat.not_le_of_gt T]
    · simp [Y];omega
  have N : seq.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (Nat.add_left_cancel e)) List.nodup_range
  have J := N.length_le_of_subset K
  simp only [seq,List.length_map,List.length_range] at J
  unfold fee
  omega

theorem flat {h : Word} {d : Nat} (H : ∀ i,i<n → h i=d) : sum n h=n*d := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,H n (by omega),ih (fun _ I => H _ (by omega)),Nat.succ_mul]

theorem attained (p : Nat) (R : r<q) (D : 2*(q-r)≤r) :
    cost p q (front p q r)=p*(q-r) := flat (fun _ I => charge R D I)

def limited (p q s r : Nat) := ∃ f g,works (p*q) q s r f g ∧ cost p q f≤p*(q-r)

theorem trade (p q s r : Nat) (R : r<q) (D : 2*(q-r)≤r) :
    limited p q s r ↔ p+(p+1)/2≤s := by
  constructor
  · exact fun ⟨_,_,W,K⟩ => spares W R K
  · intro S
    obtain ⟨B,H⟩ := ready p R D
    exact ⟨_,_,⟨fun _ I => Nat.lt_of_lt_of_le (B _ I) S,H⟩,Nat.le_of_eq (attained p R D)⟩

end Slips
