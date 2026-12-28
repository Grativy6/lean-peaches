import Stamp

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def FoldPart : Nat → Nat :=
fun a => choose (atLeast four a) two a

def Floor : Row → Row :=
fun s => mapN FoldPart s

def SwitchBit : Bool → Bool → Bool :=
fun x y => orB (andB x (notB y)) (andB (notB x) y)

def ChooseBase : Sender → Sender :=
fun f r s => SwitchBit (f r (Floor s)) (oddN (hits s three))

def UsePlan : Sender → Sender :=
fun f u v => f (EvenList u) (OddList u v)

def Tidy : Sender → Prop :=
fun f => allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => implies (sameBag r i1) (implies (sameBag s i2) (eqB (f r s) (f i1 i2)))))))

def Alternates : Sender → Prop :=
fun f => allRows (fun r => allRows (fun s => allRows (fun t => implies (Valid r s) (implies (Valid r t) (implies (StepTo s t) (deny (eqB (f r s) (f r t))))))))

def Follows : Sender → Prop :=
fun f => allRows (fun r => allRows (fun s => implies (Valid r s) (eqB (f r s) (ChooseBase f r s))))

def FolderLaw : Prop :=
allRows (fun r => allRows (fun t => implies (StepTo r t) (sameBag (Floor r) (Floor t))))

def GivenLaw : Prop :=
allSenders (fun f => implies (Tidy f) (iffP (Protects (UsePlan f)) (Alternates f)))

def RecipeLaw : Prop :=
allSenders (fun f => implies (Tidy f) (both (Tidy (ChooseBase f)) (Alternates (ChooseBase f))))

def FreedomLaw : Prop :=
allSenders (fun f => implies (Tidy f) (Protects (UsePlan (ChooseBase f))))

def FamilyLaw : Prop :=
allSenders (fun f => implies (Tidy f) (iffP (Protects (UsePlan f)) (Follows f)))

theorem map_turn {a : Nat} {r t : Row} (ok : a=2 ∨ a=4) (p : Turn a 3 r t) :
    (Floor r).Perm (Floor t) := by
  change (a::r).Perm (3::t) at p
  have e := p.map FoldPart
  rcases ok with rfl|rfl
  · exact List.Perm.cons_inv (a:=2) (l₁:=Floor r) (l₂:=Floor t) e
  · exact List.Perm.cons_inv (a:=2) (l₁:=Floor r) (l₂:=Floor t) e

theorem folder_law : FolderLaw := by
  rintro r t (h|h)
  · exact map_turn (a:=2) (Or.inl rfl) h
  · exact map_turn (a:=4) (Or.inr rfl) h

theorem naming {f : Sender} (u : Tidy f) {r s p q : Row} (h : Explains r s p q) :
    UsePlan f p q=f r s :=
  u _ _ _ _ (both_law _ _ _ _ h).1 (both_law _ _ _ _ h).2

theorem infer {r s : Row} (h : Valid r s) :
    Explains r s (Side off r s) (Side lit r s) :=
  ⟨h,List.Perm.refl _,List.Perm.refl _⟩

theorem replace_even {r i j : Row} (p : sameBag r i) (h : Valid i j) : Valid r j := by
  change r.Perm i at p
  exact ⟨fun a x => h.1 a (p.mem_iff.mp x),h.2⟩

theorem given_law : GivenLaw := by
  intro f u
  rw [show Protects (UsePlan f) ↔ FitMove (UsePlan f) from change_law _]
  constructor
  · intro test r s t h g p
    have e := test _ _ _ _ _ _ _ _ (infer h) (infer g) (List.Perm.refl r) p
    unfold deny eqB at e
    rw [naming u (infer h),naming u (infer g)] at e
    exact e
  · intro h r s i j a b c d x y z p
    have e := h r s j x.1 (replace_even z y.1) p
    have g : f r j=f i j := u r j i j z (List.Perm.refl _)
    unfold deny eqB
    rw [naming u x,naming u y,←g]
    exact e

theorem toggle {a b c : Bool} (p : b≠c) : SwitchBit a b ≠ SwitchBit a c := by
  cases a <;> cases b <;> cases c <;> first | exact False.elim (p rfl) | decide

theorem recipe_law : RecipeLaw := by
  intro f h
  constructor
  · intro r s i j p q
    have g : f r (Floor s)=f i (Floor j) :=
      h _ _ _ _ p (List.Perm.map FoldPart q)
    have l : hits s 3=hits j 3 := List.Perm.count_eq q _
    unfold ChooseBase eqB three
    rw [g,l]
  · intro r s t _ _ p
    have e : f r (Floor s)=f r (Floor t) :=
      h _ _ _ _ (List.Perm.refl _) (folder_law s t p)
    unfold ChooseBase deny eqB
    rw [e]
    exact toggle (opposite (Or.inr (one_three p).symm))

theorem freedom_law : FreedomLaw := by
  intro f h
  obtain ⟨p,e⟩ := recipe_law f h
  exact (given_law _ p).mpr e

theorem at_place (p u : Row) {a : Nat} (h : a=2 ∨ a=4) :
    StepTo (p++3::u) (p++a::u) := by
  have v : Replace a (p++3::u) (p++a::u) := ⟨p++u,List.perm_middle,List.perm_middle⟩
  have k := (replacement_law a _ _ (show a≠3 by omega)).mpr v
  rcases h with rfl|rfl
  · exact Or.inl k
  · exact Or.inr k

theorem good_swap {p u r : Row} {a b : Nat} (h : Valid r (p++a::u)) (t : 2≤b) :
    Valid r (p++b::u) := by
  refine ⟨h.1,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with k|k
    · exact h.2.1 x (List.mem_append_left _ k)
    rcases List.mem_cons.mp k with rfl|f
    · exact t
    · exact h.2.1 x (List.mem_append_right _ (List.mem_cons_of_mem _ f))
  · have e := h.2.2
    simpa only [total,List.length_append,List.length_cons] using e

theorem bit_square {a b c d : Bool} (f : a≠b) (g : c≠d) (e : b=d) : a=c := by
  revert f g e
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem walk {r : Row} {f g : Sender} (a : Alternates f) (b : Alternates g)
    (p u : Row) (h : Valid r (p++u))
    (e : f r (p++Floor u)=g r (p++Floor u)) : f r (p++u)=g r (p++u) := by
  induction u generalizing p with
  | nil => exact e
  | cons x u ih =>
    have lo : 2≤x := h.2.1 x (List.mem_append_right p List.mem_cons_self)
    have low : 2≤FoldPart x := by
      rcases Nat.lt_or_ge 4 x with m|m
      · simpa [FoldPart,choose,atLeast,four,Nat.not_le_of_gt m] using lo
      · simp [FoldPart,choose,atLeast,four,two,m]
    have step := good_swap h low
    have folded : f r (p++FoldPart x::u)=g r (p++FoldPart x::u) := by
      have next : Valid r ((p++[FoldPart x])++u) := by simpa using step
      have pe : f r ((p++[FoldPart x])++Floor u)=g r ((p++[FoldPart x])++Floor u) := by
        change f r (p++FoldPart x::Floor u)=g r (p++FoldPart x::Floor u) at e
        simpa using e
      simpa using ih _ next pe
    by_cases big : 4<x
    · have same : FoldPart x=x := by simp [FoldPart,choose,atLeast,four, Nat.not_le_of_gt big]
      rw [same] at folded
      exact folded
    rw [show FoldPart x=2 by simp [FoldPart,choose,atLeast,four,two,Nat.le_of_not_gt big]] at folded
    have h2 := good_swap h (show 2≤2 by decide)
    have h3 := good_swap h (show 2≤3 by decide)
    have mid := at_place p u (a:=2) (Or.inl rfl)
    have threeBit := bit_square (a r _ _ h3 h2 mid) (b r _ _ h3 h2 mid) folded
    rcases (show x=2 ∨ x=3 ∨ x=4 by omega) with rfl|rfl|rfl
    · exact folded
    · exact threeBit
    · have edge := at_place p u (a:=4) (Or.inr rfl)
      exact bit_square (Ne.symm (a r _ _ h3 h edge)) (Ne.symm (b r _ _ h3 h edge)) threeBit

theorem family_law : FamilyLaw := by
  intro f h
  obtain ⟨_,g⟩ := recipe_law _ h
  constructor
  · intro a r s ok
    apply walk ((given_law _ h).mp a) g [] s ok
    have z : hits (Floor s) 3=0 := by
      apply never
      intro m
      obtain ⟨i,_,k⟩ := List.mem_map.mp m
      unfold FoldPart choose atLeast at k
      split at k <;> simp_all [two,four] <;> omega
    have q : Floor (Floor s)=Floor s := by
      change (s.map FoldPart).map FoldPart=s.map FoldPart
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      unfold Function.comp FoldPart choose atLeast
      split <;> simp_all [two,four]
    change f r (Floor s)=SwitchBit (f r (Floor (Floor s))) (oddN (hits (Floor s) 3))
    rw [z,q]
    cases f r (Floor s) <;> rfl
  · intro keep
    apply (given_law _ h).mpr
    intro r s t p q edge
    unfold deny eqB
    rw [show f r s=ChooseBase f r s from keep r s p,show f r t=ChooseBase f r t from keep r t q]
    exact g r s t p q edge

end BeforeMail
