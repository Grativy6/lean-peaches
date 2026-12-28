import ReviewBridge

/-!
The Blind Review • The Same B
This prelude gives the vocabulary of common/Review.terms its Lean meaning.
The terms below use exactly the same surface syntax and bytes in both provers.
All definitions are transparent. No term or proof is translated by a prover.
-/
namespace Fusion

def someN (p : Nat → Prop) : Prop := ∃ x, p x
def everyN (p : Nat → Prop) : Prop := ∀ x, p x
def someCode (p : (Nat → Nat) → Prop) : Prop := ∃ x, p x
def everyCode (p : (Nat → Nat) → Prop) : Prop := ∀ x, p x
def someTest (p : (Nat → Nat → Bool) → Prop) : Prop := ∃ x, p x
def everyTag (p : (Nat → Nat → Nat) → Prop) : Prop := ∀ x, p x
def leN (x y : Nat) : Prop := x ≤ y
def ltN (x y : Nat) : Prop := x < y
def eqN (x y : Nat) : Prop := x = y
def plusN (x y : Nat) : Nat := x + y
def minusN (x y : Nat) : Nat := x - y
def timesN (x y : Nat) : Nat := x * y
def quotN (x y : Nat) : Nat := x / y
def both (p q : Prop) : Prop := p ∧ q
def either (p q : Prop) : Prop := p ∨ q
def implies (p q : Prop) : Prop := p → q
def denied (p : Prop) : Prop := ¬p
def iffP (p q : Prop) : Prop := p ↔ q
def isYes (b : Bool) : Prop := b = true

def Occupied : Nat → Nat → Nat → Nat → Prop :=
fun n r i j =>
  someN (fun d =>
    both (leN 1 d)
    (both (ltN d r)
    (either (eqN (plusN j d) i) (eqN (plusN j d) (plusN n i)))))

def Review : Nat → Nat → Nat → Nat → Prop :=
fun n r u v =>
  someCode (fun a => someCode (fun b => someTest (fun check =>
    both (everyN (fun i => implies (ltN i n) (ltN (a i) u)))
    (both (everyN (fun j => implies (ltN j n) (ltN (b j) v)))
    (everyN (fun i => everyN (fun j =>
      implies (ltN i n) (implies (ltN j n)
      (implies (denied (Occupied n r i j))
        (iffP (isYes (check (a i) (b j))) (eqN i j)))))))))))

def Budget : Nat → Nat → Nat → Nat → Prop :=
fun n r u v =>
  both (leN n (timesN u (quotN n (minusN (plusN n 1) r))))
       (leN n (timesN v (quotN n (minusN (plusN n 1) r))))

def MinimumLaw : Prop :=
everyN (fun n => everyN (fun r => everyN (fun u => everyN (fun v =>
  implies (leN 2 r) (implies (leN r n)
    (iffP (Review n r u v) (Budget n r u v)))))))

def SameB : Nat → Nat → Nat → Nat → Prop :=
fun e x f y =>
  both (eqN e f) (eqN x y)

def Accurate : (Nat → Nat → Nat) → (Nat → Nat → Nat) → Prop :=
fun leftCode rightCode =>
  everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y =>
    iffP (eqN (leftCode e x) (rightCode f y)) (SameB e x f y)))))

def Aligned : (Nat → Nat → Nat) → (Nat → Nat → Nat) → Prop :=
fun leftCode rightCode =>
  both (everyN (fun e => everyN (fun x => eqN (leftCode e x) (rightCode e x))))
       (everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y =>
         implies (eqN (leftCode e x) (leftCode f y)) (SameB e x f y))))))

def NamingLaw : Prop :=
everyTag (fun leftCode => everyTag (fun rightCode =>
  iffP (Accurate leftCode rightCode) (Aligned leftCode rightCode)))

def Joined : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun nextName a e x f y c =>
  both (eqN (nextName a) x) (both (SameB e x f y) (eqN (nextName y) c))

def Chain : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun nextName a e x f y c =>
  someN (fun draw => someN (fun middle =>
    both (eqN e draw) (both (eqN f draw)
    (both (eqN x middle) (both (eqN y middle)
    (both (eqN (nextName a) middle) (eqN (nextName middle) c)))))))

def JoinLaw : Prop :=
everyCode (fun nextName => everyN (fun a =>
  everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y => everyN (fun c =>
    iffP (Joined nextName a e x f y c) (Chain nextName a e x f y c))))))))

def Pack : Nat → Nat → Nat :=
fun e x => plusN (timesN (plusN e x) (plusN e x)) x

def CheckOffer : Nat → Nat → Nat → Nat → Nat → Prop :=
fun e x raw d z =>
  both (SameB e x d z) (eqN (Pack d z) raw)

def OfferLaw : Prop :=
everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y =>
  everyN (fun d => everyN (fun z =>
    iffP (CheckOffer e x (Pack f y) d z)
         (both (SameB e x f y) (SameB e x d z))))))))

def Fuse : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun nextName a e x raw y c d z =>
  both (eqN (nextName a) x)
       (both (CheckOffer e x raw d z) (eqN (nextName y) c))

def FusionLaw : Prop :=
everyCode (fun nextName => everyN (fun a =>
  everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y => everyN (fun c =>
    everyN (fun d => everyN (fun z =>
      iffP (Fuse nextName a e x (Pack f y) y c d z)
           (both (Chain nextName a e x f y c) (SameB e x d z)))))))))))

/-- The literal shared predicate reduces to the bounded-observer formulation. -/
theorem same_protocol (n r u v : Nat) :
    Review n r u v ↔ ReviewBridge.Protocol n r u v := Iff.rfl

/-- The original Lean theorem used Fin, including for each message alphabet. -/
theorem same_native {n r u v : Nat} (hn : r ≤ n) :
    Review n r u v ↔ BlindReview.CanReview n r u v :=
  (ReviewBridge.canReview_iff hn).symm

theorem minimum_law : MinimumLaw := by
  intro n r u v hr hn
  exact ReviewBridge.capacity_iff (n:=n) (r:=r) (u:=u) (v:=v) hr hn

/-- Middle seat is fixed. Its occurrence is identified here by (draw, person). -/
theorem occurrence (e x f y : Nat) : SameB e x f y ↔ (e,x) = (f,y) := by
  simp [SameB, both, eqN]

/-- On a common domain, cross-equality exactly reflects occurrence equality
    iff the encoders agree pointwise and their common code is injective. -/
theorem naming_law : NamingLaw := by
  unfold NamingLaw everyTag iffP Accurate Aligned everyN implies eqN both
  intro L R
  constructor
  · intro h
    have align : ∀ e x, L e x = R e x :=
      fun e x => (h e x e x).mpr ((occurrence e x e x).mpr rfl)
    refine ⟨align, ?_⟩
    intro e x f y eq
    exact (h e x f y).mp (eq.trans (align f y))
  · rintro ⟨align, inj⟩ e x f y
    rw [← align f y, occurrence]
    refine ⟨fun eq => (occurrence e x f y).mp (inj e x f y eq), ?_⟩
    intro eq
    cases eq
    rfl

theorem join_law : JoinLaw := by
  unfold JoinLaw everyCode everyN iffP Joined Chain SameB someN both eqN
  intro nextName a e x f y c
  constructor
  · rintro ⟨ax, ⟨rfl, rfl⟩, xc⟩
    exact ⟨e, x, rfl, rfl, rfl, rfl, ax, xc⟩
  · rintro ⟨d,b,rfl,rfl,rfl,rfl,ab,bc⟩
    exact ⟨ab, ⟨rfl, rfl⟩, bc⟩

/-- The two local edge tests and the label comparison together suffice once
    the two labels satisfy the proven naming criterion. -/
theorem checked_chain {L R : Nat → Nat → Nat} (ok : Aligned L R)
    (g : Nat → Nat) (a e x f y c : Nat) :
    (g a = x ∧ L e x = R f y ∧ g y = c) ↔ Chain g a e x f y c := by
  have names : L e x = R f y ↔ SameB e x f y := (naming_law L R).mpr ok e x f y
  rw [names]
  exact join_law g a e x f y c

/-- All local checks can pass, and even the printed name can agree. -/
theorem different_draw :
    Nat.succ 0 = 1 ∧ Nat.succ 1 = 2 ∧
      ¬ Chain Nat.succ 0 17 1 18 1 2 := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have no : 17 = (18 : Nat) := ((join_law Nat.succ 0 17 1 18 1 2).mpr h).2.1.1
  contradiction

theorem split_middle : ¬ Chain (fun x => (x+1)%5) 0 17 1 17 3 4 := by
  intro h
  have no : 1 = (3 : Nat) := ((join_law _ _ _ _ _ _ _).mpr h).2.1.2
  contradiction

/-! A concrete wire format. Left stores a pair. Right stores a single number.
An external translator proposes a pair (d,z). We never assume it is honest.
Square diagonals leave some integers unused. An unused integer cannot pass. -/

theorem pack_lt {e x f y : Nat} (lt : e+x < f+y) : Pack e x < Pack f y := by
  have bound := Nat.mul_self_le_mul_self (show e+x+1 ≤ f+y by omega)
  rw [Nat.mul_succ, Nat.succ_mul] at bound
  unfold Pack plusN timesN
  omega

theorem pack_iff (e x f y : Nat) : Pack e x = Pack f y ↔ SameB e x f y := by
  constructor
  · intro eq
    have s : e+x = f+y := by
      rcases Nat.lt_trichotomy (e+x) (f+y) with lt | mid | gt
      · exact (Nat.ne_of_lt (pack_lt lt) eq).elim
      · exact mid
      · exact (Nat.ne_of_lt (pack_lt gt) eq.symm).elim
    unfold Pack plusN timesN at eq
    rw [s] at eq
    unfold SameB both eqN
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem offer_law : OfferLaw := by
  unfold OfferLaw everyN iffP CheckOffer both eqN
  intro e x f y d z
  rw [pack_iff]
  unfold SameB both eqN
  omega

/-- The proposed witness must reproduce both records. No assumption on the
    translator is needed, even when it refuses to propose the right pair. -/
theorem offer_exists (e x f y : Nat) :
    (∃ d z, CheckOffer e x (Pack f y) d z) ↔ SameB e x f y := by
  constructor
  · rintro ⟨d,z,h⟩
    exact ((offer_law e x f y d z).mp h).1
  · intro h
    exact ⟨e,x,(offer_law e x f y e x).mpr ⟨h,⟨rfl,rfl⟩⟩⟩

theorem raw_iff (e x raw : Nat) :
    (∃ d z, CheckOffer e x raw d z) ↔ Pack e x = raw := by
  constructor
  · rintro ⟨d,z,⟨rfl,rfl⟩,he⟩
    exact he
  · intro eq
    exact ⟨e,x,⟨rfl,rfl⟩,eq⟩

/-- The right-hand local observer checked the step y → c. Its middle
    occurrence was packed on that side. The translator only proposes d,z. -/
theorem fusion_law : FusionLaw := by
  intro g a e x f y c d z
  change ((g a = x ∧ CheckOffer e x (Pack f y) d z ∧ g y = c) ↔
    (Chain g a e x f y c ∧ SameB e x d z))
  have offer : CheckOffer e x (Pack f y) d z ↔ (SameB e x f y ∧ SameB e x d z) :=
    offer_law e x f y d z
  have link : (g a = x ∧ SameB e x f y ∧ g y = c) ↔ Chain g a e x f y c :=
    join_law g a e x f y c
  rw [offer, ← link]
  exact ⟨fun ⟨p,⟨q,r⟩,s⟩ => ⟨⟨p,q,s⟩,r⟩, fun ⟨⟨p,q,s⟩,r⟩ => ⟨p,⟨q,r⟩,s⟩⟩

theorem example_keys : Pack 17 1 = 325 ∧ Pack 18 1 = 362 := ⟨rfl, rfl⟩

theorem no_fake_join (d z : Nat) :
    ¬ Fuse Nat.succ 0 17 1 362 1 2 d z := by
  intro yes
  exact different_draw.2.2 (((fusion_law Nat.succ 0 17 1 18 1 2 d z).mp yes).1)

end Fusion
