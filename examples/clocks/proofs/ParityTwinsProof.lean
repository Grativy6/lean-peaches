import ParityTwins
import CollatzMarks.Side.Modulus
import CleanPeaches.Translation.Permits

/-! The parity history itself can be arbitrarily long.
The extra bit settles every deadline query through allowance twelve
on the named families. At allowance eleven it is unnecessary. -/
namespace TwinProof
open CollatzMarks CollatzMarks.Side
open CleanPeaches.CorpusReceipt CleanPeaches.Layer
open ParityTwins (lift index firstStart secondStart bit answer)
variable {d t h : ℕ}

theorem balance (d : ℕ) : 326+729*(lift d).1=2^d*(lift d).2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [lift]
    dsimp only
    split
    · next even =>
      dsimp
      rw [ih,pow_succ,Nat.mul_assoc,show 2*((lift d).2/2)=(lift d).2 by omega]
    next odd =>
      dsimp
      rw [Nat.mul_add,←Nat.add_assoc,ih,pow_succ,Nat.mul_assoc,
        show 2*(((lift d).2+729)/2)=(lift d).2+729 by omega]
      ring

theorem split_exact (d : ℕ) : ∃ w, w%2=1 ∧
    secondStart (index d)=firstStart+2^(25+d)*w := by
  have delta (i : ℕ) :
      secondStart i=firstStart+2^25*(2187*(326+729*i)) := by
    unfold secondStart firstStart;ring
  have pick : ∃ u, u%2=1 ∧ 326+729*(index d)=2^d*u := by
    have eq := balance d
    unfold index
    generalize lift d=pair at *
    obtain ⟨i,v⟩ := pair
    dsimp only at eq ⊢
    split
    · next h => exact ⟨v,h,eq⟩
    next h =>
      refine ⟨v+729,by omega,?_⟩
      rw [Nat.mul_add,←Nat.add_assoc,eq];ring
  obtain ⟨u,odd,eq⟩ := pick
  refine ⟨2187*u,by omega,?_⟩
  rw [delta,eq,pow_add];ring

theorem paired (d : ℕ) :
    Carry.Same (25+d) firstStart (secondStart (index d)) ∧
      ¬Carry.Same (25+d+1) firstStart (secondStart (index d)) := by
  obtain ⟨w,odd,eq⟩ := split_exact d
  rw [eq,Carry.same_iff,Carry.same_iff]
  refine ⟨(Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)).symm,?_⟩
  intro same
  have dvd := Nat.add_modEq_left_iff.mp same.symm
  rw [pow_succ] at dvd
  have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) dvd
  omega

abbrev Sample := {t : ℕ // sample t}
def receipt (L : ℕ) (s : Sample) := home s % 2^L
def early (s : Sample) := By s 12 3
def a : Sample := ⟨left 0,.inl ⟨0,rfl⟩⟩
def b (d : ℕ) : Sample := ⟨right (index d),.inr ⟨_,rfl⟩⟩

theorem sources (d : ℕ) :
    home a=firstStart ∧ home (b d)=secondStart (index d) := by
  refine ⟨rfl,?_⟩
  change home (right (index d))=_
  unfold home right secondStart;ring

theorem gap (d : ℕ) :
    OpenAt (receipt (25+d)) (fun s => home s%2187) early a := by
  have same : receipt (25+d) (b d)=receipt (25+d) a := by
    rw [receipt,receipt,(sources d).1,(sources d).2]
    exact ((Carry.same_iff ..).mp (paired d).1).symm
  have trit : home (b d)%2187=home a%2187 := by
    rw [(sources d).1,(sources d).2]
    unfold firstStart secondStart;omega
  have yes : early a := twelve.mpr le_rfl
  have no : ¬early (b d) := fun h =>
    (by decide : ¬31≤3) ((other (i:=index d) le_rfl).mp h)
  exact ⟨fun pos => no (pos (b d) same trit),fun neg => neg a rfl rfl yes⟩

theorem before (s : Sample) (le : d≤11) : By s d h ↔ 31≤h := by
  rw [decode s.property (by omega),if_neg (by omega)]

theorem repaired (L d h : ℕ) (le : d≤12) :
    Decodes (receipt L) (fun s => By s d h) (fun s => bit (home s)) := by
  apply (decodes_iff ..).mpr
  intro x y _ eq
  apply propext
  rw [decode x.property le,decode y.property le]
  change flag x=flag y at eq
  rw [eq]

theorem reader (s : Sample) (le : d≤12) :
    ∃ j, answer (bit (home s)) d=some j ∧ ∀ h, By s d h ↔ j≤h := by
  have eq : bit (home s)=flag s := rfl
  rw [answer,if_neg (by omega),eq]
  exact ⟨_,rfl,fun _ => decode s.property le⟩

#print axioms TwinProof.paired
#print axioms TwinProof.gap
#print axioms TwinProof.repaired
#print axioms TwinProof.reader

end TwinProof
