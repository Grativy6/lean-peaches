import Twin

/- The collision does not depend on a canonical layout. Alternate a
   and b for the first 2r turns, then end in aa or ba. An address used
   for any earlier a is already behind the current b. -/
namespace LastPair
open Meter

variable {k n : Nat} {a b : Fin k}

def lead (a b : Fin k) : Nat → List (Fin k)
  | 0 => []
  | r+1 => b::a::lead a b r

theorem length (a b : Fin k) (r) : (lead a b r).length=2*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [lead,List.length_cons,List.length_cons,ih]
    omega

def spent (D : Device k n) (a b : Fin k) : Nat → List Nat
  | 0 => []
  | r+1 => D.out (a::lead a b r) :: spent D a b r

theorem strict (D : Device k n) {x y : Fin k} {h : List (Fin k)}
    (ne : x≠y) (l : h.length<n) : D.out (x::h)<D.out (y::x::h) := by
  have z : (x::h).length≤n := by rw [List.length_cons];omega
  have q := D.up y (x::h) z
  exact Nat.lt_of_le_of_ne q (fun e => ne (D.faithful _ _ _ _ (by omega) z e))

theorem before (D : Device k n) (ne : a≠b) {r} (room : 2*r≤n) :
    (spent D a b r).length=r ∧ (spent D a b r).Nodup ∧
    ∀ z ∈ spent D a b r, final D a z ∧ z<D.out (lead a b r) := by
  induction r with
  | zero => simp [spent]
  | succ r ih =>
    obtain ⟨len,nd,all⟩ := ih (by omega)
    have l : (lead a b r).length<n := by rw [length];omega
    have m := D.up a (lead a b r) (by omega)
    have u := strict D ne l
    rw [spent,List.length_cons,lead]
    refine ⟨by omega,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
    · intro h
      have := (all _ h).2
      omega
    intro z h
    rcases List.mem_cons.mp h with eq|p
    · subst z
      exact ⟨extend _ _ (by omega),u⟩
    have v := all _ p
    exact ⟨v.1,Nat.lt_trans (Nat.lt_of_lt_of_le v.2 m) u⟩

theorem fixed (ne : a≠b) (r : Nat) (D : Device k (2*r+1))
    (h : Exposure.limited D a (r+1)) :
    D.out (a::a::lead a b r)=D.out (a::b::lead a b r) := by
  obtain ⟨xs,c,p⟩ := h
  obtain ⟨len,nd,all⟩ := before D ne (r:=r) (by omega)
  have l := length a b r
  have left := D.up a (a::lead a b r) (by simp [l])
  have left' := D.up a (lead a b r) (by omega)
  have right := D.up a (b::lead a b r) (by simp [l])
  have right' := D.up b (lead a b r) (by omega)
  let x := D.out (a::a::lead a b r)
  let y := D.out (a::b::lead a b r)
  have px : final D a x := ⟨a::lead a b r,by rw [List.length_cons,l],rfl⟩
  have py : final D a y := ⟨b::lead a b r,by rw [List.length_cons,l],rfl⟩
  have sub : x::y::spent D a b r ⊆ xs := by
    intro z mem
    apply p
    rcases List.mem_cons.mp mem with eq|v
    · exact eq.symm ▸ px
    rcases List.mem_cons.mp v with eq|u
    · exact eq.symm ▸ py
    exact (all _ u).1
  apply Classical.byContradiction
  intro e
  have unique : (x::y::spent D a b r).Nodup := by
    rw [List.nodup_cons,List.nodup_cons]
    refine ⟨?_,?_,nd⟩
    · intro v
      rcases List.mem_cons.mp v with eq|u
      · exact e eq
      have lt := (all _ u).2
      unfold x at lt
      omega
    · intro u
      have lt := (all _ u).2
      unfold y at lt
      omega
  have q := unique.length_le_of_subset sub
  simp only [List.length_cons,len] at q
  omega

theorem universal (hk : 2≤k) {c : Fin k → Nat} (heavy : n < 2*Capacity.demand n c a)
    (ok : Capacity.feasible n c) :
    ∃ x y : List (Fin k), x.length=n ∧ y.length=n ∧ Arrival.since a x ≠ Arrival.since a y ∧
      ∀ D : Device k n, fits D c → D.out (a::x) = D.out (a::y) := by
  have v := ok.2 a
  unfold Capacity.demand at v heavy
  obtain ⟨r,e,price⟩ : ∃ r, n=2*r+1 ∧ c a=r+1 := ⟨n/2,by omega,by omega⟩
  subst n
  let b := Counts.other hk a
  have ne : a≠b := (Counts.changes hk a).symm
  have l := length a b r
  refine ⟨a::lead a b r,b::lead a b r,by rw [List.length_cons,l],
    by rw [List.length_cons,l],?_,?_⟩
  · rw [Arrival.since,ite_eq_left rfl]
    conv => rhs; rw [Arrival.since,ite_eq_right ne.symm]
    have := Arrival.index a (lead a b r)
    omega
  · intro D h
    apply fixed ne
    rw [← price]
    exact h a

end LastPair
