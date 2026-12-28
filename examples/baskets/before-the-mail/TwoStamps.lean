import ColorsByHand

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def ChooseRule : Sender → Sender → Bool → Sender :=
fun f g c u v => orB (andB (notB c) (f u v)) (andB c (g u v))

def Loose : Sender → Sender → Nat → Row → Row → Row → Row → Bool → Prop :=
fun f g k u v p q z => either (Sends f k u v p q z) (Sends g k u v p q z)

def Tagged : Sender → Sender → Nat → Row → Row → Row → Row → Bool → Bool → Prop :=
fun f g k u v p q z c => either (Sends (ChooseRule f g c) k u v p q z)
  (someN (fun n => both (eqN k (successor n)) (Sends (ChooseRule f g (notB c)) n u v p q z)))

def Guard : Sender → Sender → Prop :=
fun f g => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => allRows (fun p => allRows (fun q => allB (fun z => implies (Possible u v) (implies (Possible w t)
   (implies (Loose f g one u v p q z) (implies (Loose f g two w t p q z) (ExactMail u v w t)))))))))))

def Protected : Sender → Sender → Prop :=
fun f g => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => allRows (fun p => allRows (fun q => allB (fun z => allB (fun c => implies (Possible u v) (implies (Possible w t)
   (implies (Tagged f g one u v p q z c) (implies (Tagged f g two w t p q z c) (ExactMail u v w t))))))))))))

def Together : Sender → Sender → Prop :=
fun f g => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Possible u v) (implies (Possible w t)
   (implies (PairRoute u v w t) (eqB (f u v) (g u v))))))))

def RespectLaw : Prop :=
allSenders (fun f => allSenders (fun g => implies (Guard f g) (both (Protects f) (Protects g))))

def SharedLaw : Prop :=
allSenders (fun f => allSenders (fun g => implies (Guard f g) (Together f g)))

def PoolLaw : Prop :=
allSenders (fun f => allSenders (fun g => iffP (Guard f g)
 (both (Protects f) (both (Protects g) (Together f g)))))

def NameLaw : Prop :=
allSenders (fun f => allSenders (fun g =>
  iffP (Protected f g) (both (Protects f) (Protects g))))

def WireLaw : Prop :=
Protected Slips Fives

theorem respect_law : RespectLaw := by
  intro f g h
  exact ⟨fun _ _ _ _ _ _ _ u v x y => h _ _ _ _ _ _ _ u v (Or.inl x) (Or.inl y),
    fun _ _ _ _ _ _ _ u v x y => h _ _ _ _ _ _ _ u v (Or.inr x) (Or.inr y)⟩

theorem agree_bit {x y a b : Bool} (p : x≠a) (q : y≠a) (r : x≠b) :
    x=y ∧ a=b := by
  revert p q r
  cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem both_ends {f g : Sender} {r s i j u v w t : Row} (ok : Guard f g)
    (h : Explains r s u v) (d : Explains i j w t) (p : sameBag r i) (x : StepTo s j) :
    f u v=g u v ∧ f w t=g w t := by
  obtain ⟨a,b,l,k⟩ := corridor h d p x
  have reject := (escape h d p x).2
  have denyPair := fun z => fun y : Loose f g 1 u v a b z =>
     fun z' : Loose f g 2 w t a b z => reject (ok _ _ _ _ _ _ _ ⟨r,s,h⟩ ⟨i,j,d⟩ y z')
  exact agree_bit (fun e => denyPair (f u v) (Or.inl ⟨l,Or.inl rfl⟩) (Or.inl ⟨k,Or.inl e.symm⟩))
    (fun e => denyPair (g u v) (Or.inr ⟨l,Or.inl rfl⟩) (Or.inl ⟨k,Or.inl e.symm⟩))
    (fun e => denyPair (f u v) (Or.inl ⟨l,Or.inl rfl⟩) (Or.inr ⟨k,Or.inl e.symm⟩))

theorem shared_law : SharedLaw := by
  rintro f g ok u v w t ⟨r,s,h⟩ ⟨i,j,d⟩ e
  obtain ⟨p,x|y⟩ := (edge_law _ _ _ _ _ _ _ _ h d).mp e
  · exact (both_ends ok h d p x).1
  · exact (both_ends ok d h (List.Perm.symm p) y).2

theorem loose_bound {f g : Sender} {n u v a b z}
    (h : Loose f g n u v a b z) : Trip n u v a b := h.elim And.left And.left

theorem tighten {f g : Sender} {n u v a b z}
    (same : f u v=g u v) (h : Loose f g n u v a b z) : Sends f n u v a b z := by
  rcases h with l|k
  · exact l
  · unfold Sends
    rw [same]
    exact k

theorem pool_law : PoolLaw := by
  intro f g
  constructor
  · intro h
    exact ⟨(respect_law _ _ h).1,(respect_law _ _ h).2,shared_law _ _ h⟩
  rintro ⟨a,_,e⟩ u v w t p q z h d x y
  apply Classical.byContradiction
  intro ne
  have walk : PairRoute u v w t :=
    ⟨round_law _ _ _ _ _ _ _ _ (loose_bound x) (back_law _ _ _ _ _ (loose_bound y)),ne⟩
  have rev : PairRoute w t u v := ⟨back_law _ _ _ _ _ walk.1,
    fun b => ne ⟨List.Perm.symm b.1,List.Perm.symm b.2⟩⟩
  exact ne (a _ _ _ _ _ _ _ h d (tighten (e _ _ _ _ h d walk) x) (tighten (e _ _ _ _ d h rev) y))

theorem tag_bound {f g : Sender} {n u v a b z c}
    (h : Tagged f g n u v a b z c) : Trip n u v a b := by
  rcases h with p|⟨j,e,q⟩
  · exact p.1
  · exact trip_law _ _ _ _ _ _ (show j≤n by change n=j+1 at e;omega) q.1

theorem respective (f g : Sender) (c : Bool) :
    ChooseRule f g c=if c then g else f := by
  funext u v
  cases c <;> simp [ChooseRule,orB,andB,notB]

theorem name_law : NameLaw := by
  intro f g
  constructor
  · intro h
    have safe : ∀ c,Protects (ChooseRule f g c) := fun c _ _ _ _ _ _ _ a b x y =>
      h _ _ _ _ _ _ _ c a b (Or.inl x) (Or.inl y)
    exact ⟨by simpa only [respective,Bool.false_eq_true,ite_false] using safe false,
      by simpa only [respective,ite_true] using safe true⟩
  rintro ⟨a,b⟩ u v w t p q z c h d x y
  have safe : Protects (ChooseRule f g c) := by
    rw [respective]
    cases c
    · exact a
    · exact b
  have total := tag_bound y
  rcases x with l|⟨n,e,j⟩
  · rcases y with k|⟨n,e,j⟩
    · exact safe _ _ _ _ _ _ _ h d l k
    · change 2=n+1 at e
      rw [show n=1 by omega] at j
      exact distance_law _ _ _ _ h d (round_law _ _ _ _ _ _ _ _ l.1 (back_law _ _ _ _ _ j.1))
  · change 1=n+1 at e
    rw [show n=0 by omega] at j
    exact distance_law _ _ _ _ h d (round_law _ _ _ _ _ _ _ _ j.1 (back_law _ _ _ _ _ total))

theorem wire_law : WireLaw := name_law _ _ |>.mpr ⟨slip_law,five_law⟩

end BeforeMail
