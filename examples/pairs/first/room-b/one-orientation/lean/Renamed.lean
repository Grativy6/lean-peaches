import OneEdge.Threshold
import ReaderFamily
open OneEdge OneEdge.Cut Window.Readers
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

namespace Renamed

def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
structure Labels where
  V : Type
  fin : Fintype V
  eqV : DecidableEq V
instance (L : Labels) : Fintype L.V := L.fin
instance (L : Labels) : DecidableEq L.V := L.eqV
def fixed (n : Nat) : Labels := ⟨Fin n,inferInstance,inferInstance⟩
def every (p : Labels → Prop) := ∀ L,p L
def size (L : Labels) := Fintype.card L.V
def live (L : Labels) := ∃ x : World L.V,Active x
def free (L : Labels) := Freedom L.V
def four (L : Labels) := AllFour L.V
def plan (L : Labels) (n : Nat) :=
  ∃ key : (World L.V → Bool) → ℕ,
    (∀ b, Valid 2 b → key b < n) ∧ routed (problem L.V 2) (Valid 2) key

def Thresholds : Labels → Nat → Prop :=
fun L n => both (iffP (live L) (leN 7 n))
  (both (iffP (free L) (leN 8 n)) (iffP (four L) (leN 8 n)))

def SharpLaw : Prop :=
allN (fun n => Thresholds (fixed n) n)

def RenamingLaw : Prop :=
every (fun L => Thresholds L (size L))

def SharedLaw : Prop :=
every (fun L => iffP (plan L 1) (ltN (size L) 7))

def BitLaw : Prop :=
every (fun L => iffP (plan L 2) (leN (size L) 7))

def FourTagsLaw : Prop :=
every (fun L => allN (fun m => implies (leN 8 (size L))
    (implies (plan L m) (leN 4 m))))

theorem sharp_law : SharpLaw := by
  exact fun n => OneEdge.Cut.sharp n

theorem renaming_law : RenamingLaw := by
  intro L
  exact ⟨OneEdge.Cut.active_iff L.V,OneEdge.Cut.freedom_iff L.V,OneEdge.Cut.all_four_iff L.V⟩

theorem shared_law : SharedLaw := by
  intro L
  constructor
  · rintro ⟨k,K,T⟩
    have use := ((Window.Readers.routed_iff _ _ _).mp T).2
    by_contra N
    change ¬Fintype.card L.V < 7 at N
    obtain ⟨x,X⟩ := (OneEdge.Cut.active_iff L.V).mpr (Nat.le_of_not_lt N)
    let f := fun w : World L.V => leafBit w
    let g := fun w : World L.V => !(leafBit w)
    have F : Valid 2 f := ⟨leaf_sufficient _ (by decide),leaf_invariant _⟩
    have G : Valid 2 g := by
      refine ⟨(bit_iff _).mpr ?_,?_⟩
      · intro y z E
        have d := (bit_iff _).mp F.1 E
        simpa [g,f] using d
      · intro y z E
        exact congrArg Bool.not (leaf_invariant _ E)
    have eq : k f=k g := by have := K f F;have := K g G;omega
    have bad : leafBit x = !(leafBit x) := use f g F G eq x X
    cases a : leafBit x <;> rw [a] at bad <;> contradiction
  · intro N
    refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_succ 0, (Window.Readers.routed_iff _ _ _).mpr ⟨fun _ h => h.1,?_⟩⟩
    intro f g a b u x X
    exact (Nat.not_le_of_gt N ((OneEdge.Cut.active_iff L.V).mp ⟨x,X⟩)).elim

theorem four_tags_law : FourTagsLaw := by
  intro L m N
  rintro ⟨key,K,T⟩
  obtain ⟨x,y,X,Y,choose⟩ := (OneEdge.Cut.freedom_iff L.V).mpr N
  have use := ((Window.Readers.routed_iff _ _ _).mp T).2
  have diff (f g : World L.V → Bool) (U : Valid 2 f) (V : Valid 2 g)
      (change : f x≠g x ∨ f y≠g y) : key f≠key g := by
    intro same
    exact change.elim (fun bad => bad (use f g U V same x X)) (fun bad => bad (use f g U V same y Y))
  obtain ⟨a,A,ax,ay⟩ := choose false false
  obtain ⟨b,B,bx,bY⟩ := choose false true
  obtain ⟨c,C,cx,cy⟩ := choose true false
  obtain ⟨d,D',dx,dy⟩ := choose true true
  have ab := diff _ _ A B (Or.inr (by rw [ay,bY];decide))
  have ac := diff _ _ A C (Or.inl (by rw [ax,cx];decide))
  have ad := diff _ _ A D' (Or.inl (by rw [ax,dx];decide))
  have bc := diff _ _ B C (Or.inl (by rw [bx,cx];decide))
  have bd := diff _ _ B D' (Or.inl (by rw [bx,dx];decide))
  have cd := diff _ _ C D' (Or.inr (by rw [cy,dy];decide))
  have k1 := K _ A
  have k2 := K _ B
  have k3 := K _ C
  have k4 := K _ D'
  change 4≤m
  omega

theorem bit_law : BitLaw := by
  intro L
  constructor
  · intro P
    by_contra N
    have t : 4≤2 := four_tags_law L 2 (Nat.lt_of_not_ge N) P
    omega
  · intro N
    by_cases E : live L
    · obtain ⟨x,X⟩ := E
      refine ⟨fun f => if f x then 1 else 0,?_,(Window.Readers.routed_iff _ _ _).mpr ⟨fun _ p => p.1,?_⟩⟩
      · intros;dsimp only;split <;> decide
      intro f g F G eq y Y
      obtain ⟨a,A⟩ := OneEdge.Cut.one_orientation N F
      obtain ⟨b,B⟩ := OneEdge.Cut.one_orientation N G
      dsimp only at eq
      rw [A _ X,B _ X] at eq
      rw [A _ Y,B _ Y]
      exact (show ∀ i j u v : Bool, (if i ^^ u then 1 else 0)=(if i ^^ v then 1 else 0) →
        (j ^^ u) = (j ^^ v) by decide) _ _ _ _ eq
    · refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_succ 1,(Window.Readers.routed_iff _ _ _).mpr ⟨fun _ p => p.1,?_⟩⟩
      intro f g F G eq x X
      exact (E ⟨x,X⟩).elim

end Renamed
