import Score10
namespace Window.Digit
open Finset Seven BinarySlices.Ticket

-- A cut is an interval of occupied addresses. Order inside the list of
-- erased entries does not matter. Repeated last digits DO matter.
def cut (m : ℕ) (i : Model) (xs : List ℕ) :=
  xs.Nodup ∧ ∃ a b : ℕ,∀ x, x∈xs ↔ present m i x ∧ a≤x ∧ x≤b

def lost (w : Weights) (xs : List ℕ) := (xs.map (fun x => w (x%10))).sum
def retained (m : ℕ) (i : Model) (xs : List ℕ) (w : Weights) :=
  ∑ x ∈ row m i \ xs.toFinset, w (x%10)
def mark (z x : ℕ) := if z=x then 1 else 0
def same (m : ℕ) (i j : Model) (xs ys : List ℕ) :=
  ∀ z : ℕ, retained m i xs (mark z) = retained m j ys (mark z)
def collisionAt (m B : ℕ) := ∃ (i j : Model) (xs ys : List ℕ),
  i≠j ∧ cut m i xs ∧ cut m j ys ∧ xs.length≤B ∧ ys.length≤B ∧ same m i j xs ys

variable {m x y z h : ℕ} {i j : Model} {xs ys : List ℕ}

theorem lodged (ok : cut m i xs) {u : ℕ} (e : u∈xs) : present m i u := by
  obtain ⟨_,a,b,r⟩ := ok
  exact ((r u).mp e).1

theorem combined (lo : 2≤m) (ok : cut m i xs) (w : Weights) :
    retained m i xs w + (lost w xs + amount w (m%10) i) = ∑ x ∈ full m,w (x%10) := by
  have sub : xs.toFinset ⊆ row m i := fun _ a => lodged ok (List.mem_toFinset.mp a)
  rw [←cost w lo i,←add_assoc,retained,lost,←List.sum_toFinset _ ok.1,sum_sdiff sub]
  exact Seven.balance lo i (fun u => w (u%10))

theorem same_iff (lo : 2≤m) (a : cut m i xs) (b : cut m j ys) :
    same m i j xs ys ↔ ∀ z,
      lost (mark z) xs+amount (mark z) (m%10) i =
      lost (mark z) ys+amount (mark z) (m%10) j := by
  have eq (z : ℕ) := (combined lo a (mark z)).trans (combined lo b (mark z)).symm
  unfold same
  constructor <;> intro t z <;> have e := eq z <;> rw [t z] at e <;> omega

def fst (h : ℕ) (i : Model) := if i=0 then 1 else if i=1 then h else 2*h%10
def snd (h : ℕ) (i : Model) := if i=0 then 4*h%10 else if i=1 then (3*h+1)%10 else (2*h+1)%10

theorem split_amount (w : Weights) (r : ℕ) (u : Model) :
    amount w r u = w (fst r u)+w (snd r u) := by
  unfold amount fst snd
  split_ifs <;> rfl

theorem on_cut (p : 0<lost (mark z) ys) : ∃ y∈ys,y%10=z := by
  induction ys with
  | nil => exact (by simp [lost] at p)
  | cons a s ih =>
    by_cases e : z=a%10
    · exact ⟨a,List.mem_cons_self,e.symm⟩
    · have h : 0<lost (mark z) s := by
        simpa only [lost,List.map_cons,List.sum_cons,show mark z (a%10)=0 by simp [mark,e],
          Nat.zero_add] using p
      obtain ⟨b,m,v⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ m,v⟩

theorem needed (lo : 2≤m) (a : cut m i xs) (b : cut m j ys) (eq : same m i j xs ys)
    (p : z=fst (m%10) i ∨ z=snd (m%10) i)
    (n : z≠fst (m%10) j) (r : z≠snd (m%10) j) : ∃ y∈ys,y%10=z := by
  have h := (same_iff lo a b).mp eq z
  rw [split_amount,split_amount] at h
  simp only [mark,ite_eq_right n,ite_eq_right r] at h
  apply on_cut
  split_ifs at h <;> omega

theorem different (ph : phase h) (ne : i≠j) :
    fst h i ≠ snd h i ∧ fst h i ≠ fst h j ∧ fst h i ≠ snd h j ∧
    snd h i ≠ fst h j ∧ snd h i ≠ snd h j := by
  rcases ph with rfl|rfl|rfl|rfl <;> fin_cases i <;> fin_cases j <;>
    first | exact (ne rfl).elim | unfold fst snd; decide

theorem both_needed (lo : 2≤m) (ph : phase (m%10)) (ne : i≠j)
    (a : cut m i xs) (b : cut m j ys) (eq : same m i j xs ys) :
    ∃ u∈ys,∃ v∈ys,u%10=fst (m%10) i ∧ v%10=snd (m%10) i ∧ u≠v := by
  obtain ⟨d,f,g,p,q⟩ := different ph ne
  obtain ⟨u,r,e⟩ := needed lo a b eq (Or.inl rfl) f g
  obtain ⟨v,t,l⟩ := needed lo a b eq (Or.inr rfl) p q
  exact ⟨u,r,v,t,e,l,fun w => d (e.symm.trans ((congrArg (·%10) w).trans l))⟩

theorem bound (ok : cut m i xs) (a : x∈xs) (b : y∈xs) :
    y+1 ≤ x+xs.length+2 := by
  have sub : Icc x y ⊆ (left m i :: right m i :: xs).toFinset := by
    intro z e
    obtain ⟨l,h⟩ := mem_Icc.mp e
    obtain ⟨_,p,q,t⟩ := ok
    obtain ⟨u,s,v⟩ := (t _).mp a
    obtain ⟨w,f,g⟩ := (t _).mp b
    rw [present,Seven.present] at w
    rw [List.mem_toFinset,List.mem_cons,List.mem_cons,t,present,Seven.present]
    omega
  have h := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [Nat.card_Icc,List.length_cons,List.length_cons] at h
  omega

theorem tight (ok : cut m i xs) (a : x∈xs) (b : y∈xs)
    (clear : ∀ z,x≤z → z≤y → z≠left m i ∧ z≠right m i) :
    y+1≤x+xs.length := by
  have sub : Icc x y ⊆ xs.toFinset := by
    intro z e
    obtain ⟨l,h⟩ := mem_Icc.mp e
    obtain ⟨_,p,q,t⟩ := ok
    obtain ⟨u,s,v⟩ := (t _).mp a
    obtain ⟨w,f,g⟩ := (t _).mp b
    rw [present,Seven.present] at w
    rw [List.mem_toFinset,t,present,Seven.present]
    have := clear z l h
    omega
  have h := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [Nat.card_Icc] at h
  omega

theorem need_four (lo : 2≤m) (phase2 : m%10=2) (ne : i≠j)
    (a : cut m i xs) (b : cut m j ys) (eq : same m i j xs ys)
    (pair : i=1 ∨ i=0 ∧ j=2) : 4≤ys.length := by
  obtain ⟨u,s,v,t,e,r,_⟩ := both_needed lo (Or.inl phase2) ne a b eq
  rw [phase2] at e r
  have f := bound b s t
  have g := bound b t s
  rcases pair with rfl|⟨rfl,rfl⟩
  · change u%10=2 at e
    change v%10=7 at r
    omega
  · change u%10=1 at e
    change v%10=8 at r
    by_contra! l
    have z := tight b t s (by
      intro z y h
      change z ≠ 2*m ∧ z ≠ 4*m+1-2*m
      omega)
    omega

theorem lower_bound {B : ℕ} (lo : 2≤m) (ph : phase (m%10)) (h : collisionAt m B) :
    (if m%10=2 then 4 else 2) ≤ B := by
  obtain ⟨i,j,xs,ys,n,a,b,x,y,e⟩ := h
  split
  · rename_i u
    have t : i=1 ∨ i=0 ∧ j=2 ∨ j=1 ∨ j=0 ∧ i=2 := by
      fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | decide
    rcases t with r|r|r|r
    · exact (need_four lo u n a b e (Or.inl r)).trans y
    · exact (need_four lo u n a b e (Or.inr r)).trans y
    · exact (need_four lo u n.symm b a (fun z => (e z).symm) (Or.inl r)).trans x
    · exact (need_four lo u n.symm b a (fun z => (e z).symm) (Or.inr r)).trans x
  · obtain ⟨u,s,v,t,_,_,ne⟩ := both_needed lo ph n a b e
    have sub : [u,v] ⊆ ys := by simp [s,t]
    have z := List.Nodup.length_le_of_subset (by simp [ne] : [u,v].Nodup) sub
    exact z.trans y
end Window.Digit
