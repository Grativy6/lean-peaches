import SmallCuts

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def Caps : Row → Row → Prop :=
fun r t =>
  both (leN (addN (hits r two) (hits r three)) (successor (addN (hits t two) (hits t three))))
  (both (leN (addN (hits r two) (hits r four)) (successor (addN (hits t two) (hits t four))))
  (both (leN (addN (hits r three) (hits r four)) (successor (addN (hits t three) (hits t four))))
    (leN (addN (hits r three) (times four (hits r four)))
         (addN three (addN (hits t three) (times four (hits t four)))))))

def CapsLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Tight m r t) (implies (Short r) (implies (Short t) (Caps r t))))))

def TotalsLaw : Prop :=
allRows (fun r => allRows (fun t => implies (Caps r t) (leN (Size r) (successor (Size t)))))

def TradeLaw : Prop :=
allRows (fun r => allRows (fun t => implies (Short r) (implies (Short t)
 (implies (Caps r t) (implies (Caps t r)
  (implies (eqN (Size r) (Size t)) (implies (ltN (hits t three) (hits r three))
   (StepTo r t))))))))

def BoundedLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Tight m r t) (implies (Short r) (implies (Short t) (Shape r t))))))

def ReduceLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Tight m r t) (Shape r t))))

theorem invert {m r t} (h : Tight m r t) : Tight m t r :=
  ⟨h.2.1,h.1,Eq.symm h.2.2.1,reverse_law _ _ _ h.2.2.2⟩

theorem caps_law : CapsLaw := by
  intro m r t h p q
  have hm : 0<m := h.1.1
  obtain ⟨u,v,w,k⟩ := small_view_law m r hm p
  obtain ⟨i,j,l,o⟩ := small_view_law m t hm q
  have costs : ∀ a b, a<b →
      CopyAt a m r+CopyAt b m r≤CopyAt a m t+CopyAt b m t+3 :=
    fun _ _ lt => LostSlip.double_law _ _ _ _ _ (Nat.ne_of_lt
      (Nat.mul_lt_mul_of_pos_left lt hm)) h.2.2.2
  have ab := costs 2 3 (by decide)
  have ac := costs 2 6 (by decide)
  have bc := costs 3 6 (by decide)
  have cd := costs 4 6 (by decide)
  simp only [eqN,successor,times,addN,two,three,four,five,show 5+1=6 by rfl] at u v w k i j l o
  simp only [Caps,leN,both,addN,successor,times,two,three,four]
  omega

theorem totals_law : TotalsLaw := by
  intro r t h
  unfold Caps leN both successor addN at h
  unfold leN Size successor addN
  omega

theorem trade_law : TradeLaw := by
  intro r t p q g h e b
  simp only [Caps,leN,ltN,Size,eqN,both,addN,times,successor,two,three,four] at g h e b
  by_cases same : hits r 4=hits t 4
  · left
    apply coordinates_law _ _ (short_head p (a:=2) (by decide) (by decide))
      (short_head q (a:=3) (by decide) (by decide)) <;>
      simp [hits,eqN,two,three,four] <;> unfold hits at g h e b same <;> omega
  · right
    apply coordinates_law _ _ (short_head p (a:=4) (by decide) (by decide))
      (short_head q (a:=3) (by decide) (by decide)) <;>
      simp [hits,eqN,two,three,four] <;> unfold hits at g h e b same <;> omega

theorem bounded_law : BoundedLaw := by
  intro m r t h p q
  have a := caps_law _ _ _ h p q
  have b := caps_law _ _ _ (invert h) q p
  have u : Size r=Size t := by
    have l : Size r≤Size t+1 := totals_law _ _ a
    have g : Size t≤Size r+1 := totals_law _ _ b
    have z : r.length-2*(r.length/2)=t.length-2*(t.length/2) := h.2.2.1
    have sr : r.length=Size r := small_size_law _ p
    have st : t.length=Size t := small_size_law _ q
    omega
  rcases Nat.lt_trichotomy (hits r 3) (hits t 3) with lt|eq|gt
  · exact Or.inr (Or.inr (trade_law _ _ q p b a u.symm lt))
  · left
    simp only [Caps,leN,Size,both,addN,times,successor,two,three,four] at a b u
    exact coordinates_law _ _ p q (show hits r 2=hits t 2 by omega) eq
      (show hits r 4=hits t 4 by omega)
  · exact Or.inr (Or.inl (trade_law _ _ p q a b u gt))

theorem carry_turn {r t : Row} {x y a : Nat} (e : Turn x y r t) :
    Turn x y (a::r) (a::t) := by
  change (x::r).Perm (y::t) at e
  exact (List.Perm.swap a x _).trans ((e.cons a).trans (List.Perm.swap y a _))

theorem carry_step {r t : Row} {a : Nat} (e : StepTo r t) : StepTo (a::r) (a::t) :=
  Or.imp carry_turn carry_turn e

theorem lift_shape {r t u v : Row} {a : Nat} (l : r.Perm (a::u)) (g : t.Perm (a::v))
    (e : Shape u v) : Shape r t := by
  have carry : ∀ x y, StepTo x y → ∀ i j : Row, i.Perm (a::x) → j.Perm (a::y) → StepTo i j := by
    intro x y b i j f k
    rcases carry_step (a:=a) b with h|h
    · exact Or.inl ((f.cons 2).trans (List.Perm.trans h (k.symm.cons 3)))
    · exact Or.inr ((f.cons 4).trans (List.Perm.trans h (k.symm.cons 3)))
  rcases e with h|h|h
  · exact Or.inl (l.trans ((List.Perm.cons _ h).trans g.symm))
  · exact Or.inr (Or.inl (carry _ _ h _ _ l g))
  · exact Or.inr (Or.inr (carry _ _ h _ _ g l))

theorem smaller {m r t u v a} (h : Tight m r t)
    (f : List.Perm r (a::u)) (g : List.Perm t (a::v)) : Tight m u v := by
  refine ⟨retains h.1 f,retains h.2.1 g,?_,?_⟩
  · have e : r.length-2*(r.length/2)=t.length-2*(t.length/2) := h.2.2.1
    rw [f.length_eq,g.length_eq,List.length_cons,List.length_cons] at e
    change u.length-2*(u.length/2)=v.length-2*(v.length/2)
    omega
  · exact drop_law _ _ _ (Strip true m a) _ _
      (List.Perm.flatMap_right _ f) (List.Perm.flatMap_right _ g) h.2.2.2

theorem peel_max (m n : Nat) (r t : Row) (limit : r.length≤n)
    (h : Tight m r t) : Shape r t := by
  by_cases eq : high r=high t ∧ 4<high r
  · have f := List.perm_cons_erase (largest (s:=r) (by
      cases r
      · have u : 4<0 := eq.2;omega
      · simp))
    have mem : high r∈t := by
      rw [eq.1]
      apply largest
      cases t
      · have u : high r=0 := eq.1;omega
      · simp
    have g := List.perm_cons_erase mem
    have e := f.length_eq
    rw [List.length_cons] at e
    cases n with
    | zero => omega
    | succ k => exact lift_shape f g (peel_max m k _ _ (by omega) (smaller h f g))
  · have le : high r≤4 ∧ high t≤4 := by
      rcases Nat.lt_trichotomy (high r) (high t) with lt|same|gt
      · have e : high t≤4 := max_law _ _ _ (invert h) lt
        omega
      · omega
      · have e : high r≤4 := max_law _ _ _ h gt
        omega
    exact bounded_law _ _ _ h ⟨fun a p => (h.1.2 a p).1,le.1⟩
      ⟨fun a p => (h.2.1.2 a p).1,le.2⟩
termination_by n

theorem reduce_law : ReduceLaw := by
  intro m r t h
  exact peel_max m r.length r t (Nat.le_refl _) h

end BeforeMail
