/- Three Reviewers. The vocabulary of common/Triangle.terms. -/
namespace Triangle

abbrev Rel (D : Type) := D → D → Prop
abbrev Bit := Bool
def oneBit : Bit := true
def addBit (x y : Bit) := xor x y
def flipBit (x : Bit) := !x
def stay (x : Bit) := x
def everyType (f : Type → Prop) : Prop := ∀ D, f D
def everyRel (D : Type) (f : Rel D → Prop) : Prop := ∀ p, f p
def everyMap (D : Type) (f : (D → D) → Prop) : Prop := ∀ g, f g
def everyD (D : Type) (f : D → Prop) : Prop := ∀ x, f x
def someD (D : Type) (f : D → Prop) : Prop := ∃ x, f x
def eqD (D : Type) (x y : D) : Prop := x = y
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def implies (p q : Prop) := p → q
def denied (p : Prop) := ¬p

def MatchAt : (D : Type) → Rel D → Rel D → Prop :=
fun D p q =>
  everyD D (fun b => iffP (someD D (fun a => p a b)) (someD D (fun c => q b c)))

def Local : (D : Type) → Rel D → Rel D → Rel D → Prop :=
fun D p q r =>
  both (someD D (fun a => someD D (fun b => p a b)))
    (both (MatchAt D p q) (both (MatchAt D q r) (MatchAt D r p)))

def Fits : (D : Type) → Rel D → Rel D → Rel D → Prop :=
fun D p q r =>
  someD D (fun a => someD D (fun b => someD D (fun c =>
    both (p a b) (both (q b c) (r c a)))))

def Path : (D : Type) → Rel D → Rel D → Rel D :=
fun D p q a c =>
  someD D (fun b => both (p a b) (q b c))

def ClosureLaw : Prop :=
everyType (fun D => everyRel D (fun p => everyRel D (fun q => everyRel D (fun r =>
  iffP (Fits D p q r)
    (someD D (fun a => someD D (fun c => both (Path D p q a c) (r c a))))))))

def Carries : (D : Type) → Rel D → Rel D → Rel D → Prop :=
fun D p q r =>
  everyD D (fun a => everyD D (fun b => implies (p a b)
    (someD D (fun c => both (p a b) (both (q b c) (r c a))))))

def CoveredByPath : (D : Type) → Rel D → Rel D → Rel D → Prop :=
fun D p q r =>
  everyD D (fun a => everyD D (fun b => implies (p a b) (Path D q r b a)))

def LosslessLaw : Prop :=
everyType (fun D => everyRel D (fun p => everyRel D (fun q => everyRel D (fun r =>
  iffP (both (Carries D p q r) (both (Carries D q r p) (Carries D r p q)))
       (both (CoveredByPath D p q r)
             (both (CoveredByPath D q r p) (CoveredByPath D r p q)))))))

def Exact : (D : Type) → D → D → Rel D :=
fun D i j x y => both (eqD D i x) (eqD D j y)

def ExactLaw : Prop :=
everyType (fun D => everyD D (fun a => everyD D (fun b =>
  everyD D (fun u => everyD D (fun c => everyD D (fun v => everyD D (fun w =>
    iffP (Local D (Exact D a b) (Exact D u c) (Exact D v w))
         (Fits D (Exact D a b) (Exact D u c) (Exact D v w)))))))))

def Graph : (D : Type) → (D → D) → Rel D :=
fun D f x y => eqD D (f x) y

def FixedLaw : Prop :=
everyType (fun D => everyMap D (fun f => everyMap D (fun g => everyMap D (fun h =>
  iffP (Fits D (Graph D f) (Graph D g) (Graph D h))
       (someD D (fun a => eqD D (h (g (f a))) a))))))

def Rule : Rel Bit → Bit → Prop :=
fun p s => everyD Bit (fun i => everyD Bit (fun j =>
  iffP (p i j) (eqD Bit (addBit i s) j)))

def Odd : Rel Bit → Rel Bit → Rel Bit → Prop :=
fun p q r =>
  someD Bit (fun u => someD Bit (fun v => someD Bit (fun w =>
    both (Rule p u) (both (Rule q v)
      (both (Rule r w) (eqD Bit (addBit (addBit u v) w) oneBit))))))

def ObstructionLaw : Prop :=
everyRel Bit (fun p => everyRel Bit (fun q => everyRel Bit (fun r =>
  iffP (both (Local Bit p q r) (denied (Fits Bit p q r))) (Odd p q r))))

def WitnessLaw : Prop :=
both (Local Bit (Graph Bit stay) (Graph Bit stay) (Graph Bit flipBit))
     (denied (Fits Bit (Graph Bit stay) (Graph Bit stay) (Graph Bit flipBit)))

/- A two-step path can be computed without looking at the third reviewer. -/
theorem closure_law : ClosureLaw := by
  intro D p q r
  constructor
  · rintro ⟨a,b,c,h,k,l⟩
    exact ⟨a,c,⟨b,h,k⟩,l⟩
  · rintro ⟨a,c,⟨b,h,k⟩,l⟩
    exact ⟨a,b,c,h,k,l⟩

variable {D : Type} {p q r : Rel D}

theorem one_side : Carries D p q r ↔ CoveredByPath D p q r := by
  constructor
  · intro h a b e
    obtain ⟨c,_,f,g⟩ := h a b e
    exact ⟨c,f,g⟩
  · intro h a b e
    obtain ⟨c,f,g⟩ := h a b e
    exact ⟨c,e,f,g⟩

theorem lossless_law : LosslessLaw := by
  intro D p q r
  exact and_congr one_side (and_congr one_side one_side)

theorem match_exact (a b u c : D) :
    MatchAt D (Exact D a b) (Exact D u c) ↔ b = u := by
  constructor
  · intro h
    obtain ⟨_,k,_⟩ := (h b).mp ⟨a,rfl,rfl⟩
    exact Eq.symm k
  · rintro rfl x
    constructor
    · rintro ⟨_,_,h⟩
      exact ⟨c,h,rfl⟩
    · rintro ⟨_,h,_⟩
      exact ⟨a,rfl,h⟩

theorem exact_law : ExactLaw := by
  intro D a b u c v w
  constructor
  · rintro ⟨_,s,t,h⟩
    exact ⟨a,b,c,⟨rfl,rfl⟩,⟨((match_exact _ _ _ _).mp s).symm,rfl⟩,
      ((match_exact _ _ _ _).mp t).symm,(match_exact _ _ _ _).mp h⟩
  · rintro ⟨x,y,z,⟨ax,by'⟩,⟨uy,cz⟩,vz,wx⟩
    exact ⟨⟨a,b,rfl,rfl⟩,(match_exact _ _ _ _).mpr (Eq.trans by' (Eq.symm uy)),
        (match_exact _ _ _ _).mpr (Eq.trans cz (Eq.symm vz)),
        (match_exact _ _ _ _).mpr (Eq.trans wx (Eq.symm ax))⟩

theorem fixed_law : FixedLaw := by
  intro D f g h
  constructor
  · rintro ⟨a,b,c,u,v,w⟩
    change f a = b at u
    change g b = c at v
    subst b c
    exact ⟨a,w⟩
  · rintro ⟨a,hx⟩
    exact ⟨a,f a,g (f a),rfl,rfl,hx⟩

/- Rotate so that one argument can deal with each side of the triangle. -/
theorem rotate_empty (e : ¬ Fits D p q r) : ¬ Fits D q r p := by
  rintro ⟨b,c,a,f,g,h⟩
  exact e ⟨a,b,c,h,f,g⟩

section Bits
variable {P Q R : Rel Bit} {a b c : Bit}

theorem flip_twice (a : Bit) : flipBit (flipBit a) = a := by cases a <;> rfl
theorem split_bit (x a : Bit) : x = a ∨ x = flipBit a := by
  cases x <;> cases a <;> decide

/-- Following two rows, a return is required by support. If the draw is empty,
    the return must land on the other value of the starting seat. -/
theorem turn (m : MatchAt Bit Q R) (e : ¬ Fits Bit P Q R)
    (ab : P a b) (bc : Q b c) : R c (flipBit a) := by
  obtain ⟨x,k⟩ := (m c).mp ⟨b,bc⟩
  rcases split_bit x a with h | h
  · exact False.elim (e ⟨a,b,c,ab,bc,h ▸ k⟩)
  · exact h ▸ k

/-- The two rows on P are forced, and both cross rows would make triangles. -/
theorem pin_rule (e : ¬ Fits Bit P Q R)
    (p₀ : P a b) (p₁ : P (flipBit a) (flipBit b))
    (q₀ : Q b c) (q₁ : Q (flipBit b) (flipBit c))
    (r₀ : R c (flipBit a)) (r₁ : R (flipBit c) a) :
    Rule P (addBit a b) := by
  have u : ¬ P a (flipBit b) := fun k => e ⟨a,_,_,k,q₁,r₁⟩
  have v : ¬ P (flipBit a) b := fun k => e ⟨_,b,c,k,q₀,r₀⟩
  have x₀ : addBit a (addBit a b) = b := by cases a <;> cases b <;> rfl
  have x₁ : addBit (flipBit a) (addBit a b) = flipBit b := by cases a <;> cases b <;> rfl
  intro i j
  change P i j ↔ addBit i (addBit a b) = j
  rcases split_bit i a with hi | hi <;> rw [hi]
  · rw [x₀]
    exact ⟨fun h => (split_bit j b).elim Eq.symm (fun hj => (u (hj ▸ h)).elim),
      fun h => h ▸ p₀⟩
  · rw [x₁]
    exact ⟨fun h => (split_bit j b).elim (fun hj => (v (hj ▸ h)).elim) Eq.symm,
      fun h => h ▸ p₁⟩

theorem forced_odd (m : Local Bit P Q R) (e : ¬ Fits Bit P Q R) : Odd P Q R := by
  obtain ⟨⟨x,y,p₀⟩,pq,qr,rp⟩ := m
  obtain ⟨z,q₀⟩ := (pq y).mp ⟨x,p₀⟩
  have e' := rotate_empty e
  have e'' := rotate_empty e'
  have r₀ := turn qr e p₀ q₀
  have p₁ := turn rp e' q₀ r₀
  have q₁ := turn pq e'' r₀ p₁
  have back := turn qr e p₁ q₁
  have r₁ := back
  rw [flip_twice] at r₁
  refine ⟨addBit x y,addBit y z,addBit z (flipBit x),
    pin_rule e p₀ p₁ q₀ q₁ r₀ r₁,
    pin_rule e' q₀ q₁ r₀ back p₁ ?_,
    pin_rule e'' r₀ back p₁ ?_ q₁ ?_,?_⟩
  · rw [flip_twice]
    exact p₀
  · rw [flip_twice, flip_twice]
    exact p₀
  · rw [flip_twice]
    exact q₀
  · cases x <;> cases y <;> cases z <;> rfl

theorem rule_match {u v : Bit} (hu : Rule P u) (hv : Rule Q v) : MatchAt Bit P Q := by
  intro y
  have h : addBit (addBit y u) u = y := by cases y <;> cases u <;> rfl
  exact ⟨fun _ => ⟨_,(hv y _).mpr rfl⟩,
    fun _ => ⟨addBit y u,(hu _ _).mpr h⟩⟩

theorem odd_fails (odd : Odd P Q R) : Local Bit P Q R ∧ ¬ Fits Bit P Q R := by
  obtain ⟨u,v,w,f,g,h,par⟩ := odd
  refine ⟨⟨⟨false,_,(f false _).mpr rfl⟩,rule_match f g,rule_match g h,rule_match h f⟩,?_⟩
  rintro ⟨x,y,z,i,j,k⟩
  have ij : addBit x u = y := (f x y).mp i
  have jk : addBit y v = z := (g y z).mp j
  have ki : addBit z w = x := (h z x).mp k
  subst y z
  have bad : ∀ a b c d : Bit, addBit (addBit a b) c = oneBit →
      addBit (addBit (addBit d a) b) c ≠ d := by decide
  exact bad u v w x par ki

theorem obstruction_law : ObstructionLaw := by
  intro p q r
  exact ⟨fun h => forced_odd h.1 h.2,odd_fails⟩

theorem witness_law : WitnessLaw := by
  apply odd_fails
  refine ⟨false,false,true,?_,?_,?_,rfl⟩ <;>
    intro i j <;> cases i <;> exact Iff.rfl

end Bits
end Triangle
