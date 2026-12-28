import RidgeGap

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def Short : Row → Prop :=
fun r => both (allN (fun a => implies (has a r) (leN two a))) (leN (high r) four)

def Size : Row → Nat :=
fun r => addN (hits r two) (addN (hits r three) (hits r four))

def Visible : Nat → Row → Prop :=
fun m r => both (eqN (CopyAt two m r) (times two (hits r two)))
  (both (eqN (CopyAt three m r) (times two (hits r three)))
    (both (eqN (CopyAt four m r) (addN (hits r three) (times two (hits r four))))
      (eqN (CopyAt (successor five) m r) (times two (hits r four)))))

def Turn : Nat → Nat → Row → Row → Prop :=
fun a b r t => sameBag (push a r) (push b t)

def StepTo : Row → Row → Prop :=
fun r t => either (Turn two three r t) (Turn four three r t)

def Shape : Row → Row → Prop :=
fun r t => either (sameBag r t) (either (StepTo r t) (StepTo t r))

def SmallSizeLaw : Prop :=
allRows (fun r => implies (Short r) (eqN (total r) (Size r)))

def SmallViewLaw : Prop :=
allN (fun m => allRows (fun r => implies (ltN zero m) (implies (Short r) (Visible m r))))

def CoordinatesLaw : Prop :=
allRows (fun r => allRows (fun t => implies (Short r) (implies (Short t)
   (implies (eqN (hits r two) (hits t two))
    (implies (eqN (hits r three) (hits t three))
     (implies (eqN (hits r four) (hits t four)) (sameBag r t)))))))

theorem short_case {a : Nat} {r : Row} (h : Short r) (e : a∈r) :
    a=2 ∨ a=3 ∨ a=4 := by
  have lo : 2≤a := h.1 _ e
  have hi : a≤4 := Nat.le_trans (upper_mem e) h.2
  omega

theorem short_tail {a : Nat} {r : Row} (h : Short (a::r)) : Short r :=
  ⟨fun b e => h.1 b (List.mem_cons_of_mem _ e),
   (maximum r 4).mpr (fun _ e => Nat.le_trans (upper_mem (List.mem_cons_of_mem _ e)) h.2)⟩

theorem short_head {a : Nat} {r : Row} (h : Short r) (lo : 2≤a) (hi : a≤4) :
    Short (a::r) := by
  refine ⟨?_,(maximum _ 4).mpr ?_⟩
  · intro b p
    rcases List.mem_cons.mp p with rfl|e
    · exact lo
    · exact h.1 b e
  · intro b p
    rcases List.mem_cons.mp p with rfl|e
    · exact hi
    · exact Nat.le_trans (upper_mem e) h.2

theorem small_size_law : SmallSizeLaw := by
  intro r h
  induction r with
  | nil => rfl
  | cons a t ih =>
    have e := ih (short_tail h)
    rcases short_case h List.mem_cons_self with rfl|rfl|rfl <;>
      simp [Size,total,eqN,hits,addN,two,three,four] at e ⊢ <;> omega

theorem small_view_law : SmallViewLaw := by
  intro m r hm h
  change 0<m at hm
  have n : m*2≠m*3 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have p : m*2≠m*4 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have q : m*2≠m*6 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have f : m*3≠m*4 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have g : m*3≠m*6 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have u : m*4≠m*6 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have s2 : Strip true m 2 = [m*2,m*2] := rfl
  have s3 : Strip true m 3 = [m*3,m*4,m*3] := rfl
  have s4 : Strip true m 4 = [m*4,m*6,m*6,m*4] := rfl
  induction r with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a t ih =>
    have e := ih (short_tail h)
    simp only [Visible,both,eqN,hits,times,CopyAt,Second,lit,successor,addN,two,three,four,five,
      show 5+1=6 by rfl] at e ⊢
    rw [show Sheet true m (a::t)=Strip true m a++Sheet true m t from rfl]
    rcases short_case h List.mem_cons_self with rfl|rfl|rfl
    · simp [s2,n,p,q];omega
    · simp [s3,Ne.symm n,Ne.symm p,f,g,u,Ne.symm f];omega
    · simp [s4,Ne.symm p,Ne.symm q,Ne.symm f,Ne.symm g,u,Ne.symm u];omega

theorem coordinates_law : CoordinatesLaw := by
  intro r t p q x y z
  apply List.perm_iff_count.mpr
  intro b
  rcases (show b=2 ∨ b=3 ∨ b=4 ∨ (b≠2 ∧ b≠3 ∧ b≠4) by omega) with rfl|rfl|rfl|h
  · exact x
  · exact y
  · exact z
  · have u : b∉r := fun e => by have := short_case p e;omega
    have v : b∉t := fun e => by have := short_case q e;omega
    exact (never u).trans (never v).symm

end BeforeMail
