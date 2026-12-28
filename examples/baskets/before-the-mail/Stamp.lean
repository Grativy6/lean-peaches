import Dispatch

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

abbrev Sender := Row → Row → Bool
def allSenders (p : Sender → Prop) := ∀ f,p f
abbrev Decision := Row → Row → Bool → Bool
def allDecisions (p : Decision → Prop) := ∀ f,p f

def Sends : Sender → Nat → Row → Row → Row → Row → Bool → Prop :=
fun f k u v p q z => both (Trip k u v p q)
  (either (eqB (f u v) z) (someN (fun n => both (eqN k (successor n)) (Trip n u v p q))))

def Protects : Sender → Prop :=
fun f => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => allRows (fun p => allRows (fun q => allB (fun z =>
  implies (Possible u v) (implies (Possible w t)
    (implies (Sends f one u v p q z) (implies (Sends f two w t p q z) (ExactMail u v w t)))))))))))

def Colors : Sender → Prop :=
fun f => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Possible u v) (implies (Possible w t)
  (implies (PairRoute u v w t) (deny (eqB (f u v) (f w t)))))))))

def Slips : Sender :=
fun u v => oddN (addN (total u) (total v))

def Fives : Sender :=
fun u v => oddN (hits (OddList u v) three)

def Chains : Sender :=
fun u v => oddN (addN (total (EvenList u)) (total (OddList u v)))

def FitMove : Sender → Prop :=
fun f => allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Explains r s u v) (implies (Explains i1 i2 w t)
  (implies (sameBag r i1) (implies (StepTo s i2) (deny (eqB (f u v) (f w t))))))))))))))

def CriterionLaw : Prop :=
allSenders (fun f => iffP (Protects f) (Colors f))

def ChangeLaw : Prop :=
allSenders (fun f => iffP (Protects f) (FitMove f))

def SlipLaw : Prop :=
Protects Slips

def FiveLaw : Prop :=
Protects Fives

def ChainLaw : Prop :=
deny (Protects Chains)

def ConstantLaw : Prop :=
allB (fun c => deny (Protects (fun _ _ => c)))

def RefuteLaw : Prop :=
allSenders (fun f => allDecisions (fun g =>
  implies (allRows (fun p => allRows (fun q =>
    implies (Trip one blank SixTwos p q) (eqB (g p q (f p q)) lit))))
  (someRow (fun p => someRow (fun q =>
    both (Trip two blank NewPeak p q) (eqB (g p q (f p q)) lit))))))

theorem required {f : Sender} (ok : Protects f) : FitMove f := by
  intro r s i j u v w t h d p x eq
  obtain ⟨a,b,l,g⟩ := corridor h d p x
  have reject := (escape h d p x).2
  exact reject (ok u v w t a b (f u v) ⟨r,s,h⟩ ⟨i,j,d⟩ ⟨l,Or.inl rfl⟩ ⟨g,Or.inl (Eq.symm eq)⟩)

theorem forced {f : Sender} (g : FitMove f) : Colors f := by
  rintro u v w t ⟨r,s,h⟩ ⟨i,j,d⟩ close eq
  obtain ⟨p,x|y⟩ := (edge_law _ _ _ _ _ _ _ _ h d).mp close
  · exact g _ _ _ _ _ _ _ _ h d p x eq
  · exact g _ _ _ _ _ _ _ _ d h (List.Perm.symm p) y (Eq.symm eq)

theorem enough {f : Sender} (g : Colors f) : Protects f := by
  rintro u v w t p q z h d ⟨x,s⟩ ⟨y,b⟩
  have step : Trip 3 u v w t := round_law _ _ _ _ _ _ _ _ x (back_law _ _ _ _ _ y)
  rcases s with i|⟨n,e,l⟩
  · rcases b with j|⟨n,e,l⟩
    · exact Classical.byContradiction (fun ne =>
        g _ _ _ _ h d ⟨step,ne⟩ (Eq.trans i (Eq.symm j)))
    · change 2=n+1 at e
      rw [show n=1 by omega] at l
      exact distance_law _ _ _ _ h d (round_law _ _ _ _ _ _ _ _ x (back_law _ _ _ _ _ l))
  · change 1=n+1 at e
    rw [show n=0 by omega] at l
    exact distance_law _ _ _ _ h d (round_law _ _ _ _ _ _ _ _ l (back_law _ _ _ _ _ y))

theorem criterion_law : CriterionLaw := by
  intro f
  exact ⟨fun p => forced (required p),enough⟩

theorem change_law : ChangeLaw := by
  intro f
  exact ⟨required,fun g => enough (forced g)⟩

theorem opposite {x y : Nat} (e : x+1=y ∨ y+1=x) : oddN x ≠ oddN y := by
  unfold oddN
  intro h
  by_cases a : x%2=1
  · have g : decide (y%2=1)=true := h ▸ decide_eq_true a
    have k := of_decide_eq_true g
    omega
  · have g : decide (x%2=1)=true := by rw [h];exact decide_eq_true (by omega)
    exact a (of_decide_eq_true g)

theorem next_length {r t : Row} (m : Nat) (h : StepTo r t) :
    (Second m r).length+1=(Second m t).length ∨
    (Second m t).length+1=(Second m r).length := by
  have compare : ∀ a, Turn a 3 r t →
      a+(Second m r).length=3+(Second m t).length := by
    intro a p
    have g : (Strip true m a++Second m r).Perm (Strip true m 3++Second m t) :=
      List.Perm.flatMap_right _ p
    have e := g.length_eq
    rw [List.length_append,List.length_append,
      show (Strip true m a).length=a from length_law true m a,
      show (Strip true m 3).length=3 from length_law true m 3] at e
    exact e
  rcases h with h|h
  · have e := compare 2 h
    omega
  · have e := compare 4 h
    omega

theorem slip_law : SlipLaw := by
  apply (change_law _).mpr
  intro r s i j u v w t h d p x
  have e := product_eq (r:=r) (t:=i) p
  have a : (Sheet off (timesAll r) r).Perm (Sheet off (timesAll i) i) := by
    rw [e];exact List.Perm.flatMap_right _ p
  have b : u.Perm w := (List.Perm.trans h.2.1 a).trans (List.Perm.symm d.2.1)
  have c : v.Perm (Second (timesAll r) s) := h.2.2
  have l : t.Perm (Second (timesAll i) j) := d.2.2
  rw [e] at c
  apply opposite
  change u.length+v.length+1=w.length+t.length ∨ w.length+t.length+1=u.length+v.length
  rw [b.length_eq,c.length_eq,l.length_eq]
  have g := next_length (timesAll i) x
  omega

theorem five_law : FiveLaw := by
  apply (change_law _).mpr
  intro r s i j u v w t h d _ x
  have p : (OddList u v).Perm s := (both_law _ _ _ _ h).2
  have q : (OddList w t).Perm j := (both_law _ _ _ _ d).2
  apply opposite
  right
  change (OddList w t).count 3+1=(OddList u v).count 3
  rw [p.count_eq 3,q.count_eq 3]
  exact (one_three x).symm

theorem tested_pair : PairRoute blank SixTwos blank NewPeak := by
  obtain ⟨_,_,ne,x,y,z⟩ := witness_law
  exact ⟨round_law _ _ _ _ _ _ _ _ x (round_law _ _ _ _ _ _ _ _ y z),ne⟩

theorem chain_law : ChainLaw := by
  intro g
  obtain ⟨p,q,_⟩ := witness_law
  exact (criterion_law _).mp g _ _ _ _ p q tested_pair rfl

theorem constant_law : ConstantLaw := by
  intro c g
  obtain ⟨p,q,_⟩ := witness_law
  exact (criterion_law _).mp g _ _ _ _ p q tested_pair rfl

theorem refute_law : RefuteLaw := by
  intro f g h
  obtain ⟨_,_,_,x,y,z⟩ := witness_law
  exact ⟨blank,AfterOne,back_law _ _ _ _ _ (round_law _ _ _ _ _ _ _ _ y z),h _ _ x⟩

end BeforeMail
