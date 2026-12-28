import Codes
namespace Warning
open FirstOffer

def capacity (n : Nat) := if n<2 then 1 else price n
def answer (h : List Nat) (i : Nat) := decide (i∉h ∨ h.head?=some i)
def view (n q : Nat) := decode n (q % price n)
def monitor (n : Nat) : Machine :=
  ⟨0,fun q i => encode n (i::view n q),fun q i => answer (view n q) i⟩

theorem online (n : Nat) (h : List Nat) (v : valid n h) :
    after (monitor n) h=encode n h := by
  induction h with
  | nil => rfl
  | cons i t ih =>
    have vt : valid n t := fun j hj => v j (List.mem_cons_of_mem _ hj)
    rw [after,ih vt]
    change encode n (i::decode n (encode n t % price n))=_
    rw [Nat.mod_eq_of_lt (fits_code n vt)]
    symm
    apply same_code n v
    refine ⟨rfl,?_⟩
    intro j hj
    have e := (decode_code n vt).2 j hj
    simp only [List.mem_cons,e]

theorem watch (n m : Nat) (room : price n ≤ m) :
    bounded n m (monitor n) ∧ correct n (monitor n) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · change 0<m
    unfold price at room;omega
  · intro q i _ hi
    have w : valid n (view n q) :=
      (word_valid _ _ (Nat.mod_lt _ (by unfold price;omega))).1
    exact Nat.lt_of_lt_of_le (fits_code _ (valid_cons hi w)) room
  · intro h v _ i hi
    rw [online n h v]
    change answer (decode n (encode n h % price n)) i = true ↔ _
    rw [Nat.mod_eq_of_lt (fits_code n v)]
    obtain ⟨head,mem⟩ := decode_code n v
    simp only [answer,pass,decide_eq_true_eq,head,mem i hi]

theorem enough (n m : Nat) (room : price n ≤ m) : solves n m := ⟨monitor n,watch n m room⟩

theorem small (n m : Nat) (tiny : n<2) (room : 1≤m) : solves n m := by
  refine ⟨⟨0,fun _ _ => 0,fun _ _ => true⟩,⟨room,fun _ _ _ _ => room⟩,?_⟩
  intro h v _ i hi
  refine ⟨fun _ => ?_,fun _ => rfl⟩
  cases h with
  | nil => exact Or.inl (by simp)
  | cons j t =>
    have hj := v j (by simp)
    exact Or.inr (by simp [show j=i by omega])

theorem pigeon (N m : Nat) (f : Nat → Nat) (fit : ∀ i, i<N → f i<m)
    (inj : ∀ i j, i<N → j<N → f i=f j → i=j) : N≤m := by
  have uniq : ∀ l : List Nat, valid N l → l.Nodup → (l.map f).Nodup := by
    intro l
    induction l with
    | nil => exact fun _ _ => List.nodup_nil
    | cons i l ih =>
      intro v d
      obtain ⟨out,nd⟩ := List.nodup_cons.mp d
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih (fun j hj => v _ (List.mem_cons_of_mem _ hj)) nd⟩
      intro u
      obtain ⟨j,hj,e⟩ := List.mem_map.mp u
      have eq := inj j i (v _ (List.mem_cons_of_mem _ hj)) (v i (by simp)) e
      exact out (eq ▸ hj)
  have le : (List.range N).map f ⊆ List.range m := by
    intro i mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (fit j (List.mem_range.mp hj))
  have nd := uniq (List.range N) (fun _ hi => List.mem_range.mp hi) List.nodup_range
  simpa using nd.length_le_of_subset le

theorem need (n m : Nat) (hn : 2≤n) (has : solves n m) : price n ≤ m := by
  obtain ⟨L,fit,ok⟩ := has
  apply pigeon _ _ (fun q => after L (decode n q))
  · intro q h
    exact fits_after fit (word_valid n q h).1
  · intro a b ha hb eq
    obtain ⟨va,aa⟩ := word_valid _ _ ha
    obtain ⟨vb,ab⟩ := word_valid _ _ hb
    have sameView := (recover hn va vb).mp (compare ok va vb aa ab eq)
    have matchCodes := same_code n va sameView
    rwa [code_decode _ _ ha,code_decode _ _ hb] at matchCodes

theorem exactPrice (n m : Nat) : solves n m ↔ capacity n ≤ m := by
  unfold capacity
  split
  · rename_i hn
    refine ⟨?_,small _ _ hn⟩
    rintro ⟨L,fit,_⟩
    have := fit.1;omega
  · rename_i hn
    exact ⟨need _ _ (by omega),enough _ _⟩

-- One continuation of length two that no correct warning listener can lose.
theorem probe : pass [1,0] 0 ↔ pass [2,0] 0 := by simp [pass]
theorem separate : ¬two 3 [1,0] [2,0] := by
  intro a
  have b := (a 1 (by decide)).2 (Or.inr rfl) 2 (by decide)
  simp [pass] at b
end Warning
