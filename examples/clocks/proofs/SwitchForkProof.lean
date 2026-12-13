import SwitchFork
import CollatzMarks.Neighbor.Final
import CleanPeaches.Translation.Permits

/-! Even with an exact rise length, the modular reading used to
choose the clock must see a moving bit. This concerns the two
specified clock pairs, without a claim about first meetings. -/
namespace SwitchForkProof
open CollatzMarks Neighbor Neighbor.Turn Neighbor.Clocks
open CleanPeaches.Layer CleanPeaches.CorpusReceipt SwitchFork

def slot (a : Reading) := Turn.index a.old a.lift
def number (a : Reading) := origin (slot a)
def reading (m : ℕ) (a : Reading) := (a.old,a.rank,number a%m)
def blank (_ : Reading) := ()
def question (a : Reading) := Right a.q a.rank

theorem unpack {x v z : ℕ} (e : x=2^v*z) (odd : z%2=1) : split x=(v,z) := by
  subst x
  induction v with
  | zero => simp [SwitchFork.split,odd]
  | succ v ih =>
    have p : 0<2^v*z := Nat.mul_pos (by positivity) (by omega)
    rw [pow_succ,mul_right_comm,SwitchFork.split,if_neg (by omega),
      Nat.mul_div_cancel _ (by decide : 0<2),ih]

theorem scaled (a : Reading) :
    ∃ z, SwitchFork.seed (slot a)=2^a.rise*z ∧ z%2=1 ∧ a.unit=3*z := by
  have eq : 3*SwitchFork.seed (slot a)=2^a.rise*a.unit := by
    rw [←a.split]; unfold SwitchFork.seed slot Turn.index line;ring
  have d := ((by decide : Nat.Coprime 2 3).pow_left a.rise).dvd_of_dvd_mul_left
    (show 2^a.rise ∣ 3*SwitchFork.seed (slot a) from ⟨_,eq⟩)
  obtain ⟨z,h⟩ := d
  rw [h,mul_left_comm] at eq
  have e := Nat.mul_left_cancel (Nat.two_pow_pos a.rise) eq
  have := a.exactUnit
  exact ⟨_,h,by omega,e.symm⟩

theorem length (a : Reading) : rank (slot a)=a.rank := by
  obtain ⟨z,h,odd,_⟩ := scaled a
  rw [rank,unpack h odd];rfl

theorem place (a : Reading) {z : ℕ}
    (e : SwitchFork.seed (slot a)=2^a.rise*z) (odd : z%2=1) :
    bit (number a) a.rank=z/2%2 := by
  have eq : number a+11=2^(a.rank+5)*z := by
    calc
      _ = 2048*SwitchFork.seed (slot a) := by unfold number origin SwitchFork.seed;ring
      _ = _ := by rw [e,Reading.rank,show 6+a.rise+5=11+a.rise by omega,
        pow_add,mul_assoc];rfl
  have pos : 11≤2^(a.rank+5) :=
    le_trans (by decide : 11≤2^5) (Nat.pow_le_pow_right (by decide) (by omega))
  have h : number a = (2^(a.rank+5)-11)+2^(a.rank+6)*(z/2) := by
    have scale := congrArg (fun i => 2^(a.rank+5)*i)
      (show z=1+2*(z/2) by omega)
    rw [mul_add,mul_one,←mul_assoc] at scale
    rw [pow_succ 2 (a.rank+5)]
    omega
  rw [bit,h,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (by rw [pow_succ 2 (a.rank+5)];omega),zero_add]

private theorem residue (r : ℕ) : 3^r%4=1+2*(r%2) := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ];omega

theorem choose (a : Reading) : upper (number a) (rank (slot a))=a.high := by
  obtain ⟨z,h,odd,u⟩ := scaled a
  rw [length,upper,place a h odd,Reading.high,u,Nat.mul_mod (3^a.rank),residue]
  rcases (show a.rank%2=0 ∨ a.rank%2=1 by omega) with eq|eq <;>
    rw [eq] <;> simp only [decide_eq_decide] <;> norm_num <;> omega

theorem detected (a : Reading) : question a ↔ bit (number a) a.rank=a.rank%2 := by
  rw [question,(directions a).2,←choose,length,upper,decide_eq_true_eq]

theorem one_bit (m : ℕ) :
    Decodes (reading m) question (fun a => (⟨bit (number a) a.rank,
      Nat.mod_lt _ (by decide : 0<2)⟩ : Fin 2)) := by
  apply (decodes_iff ..).mpr
  intro a b e f
  have same := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) e
  change a.rank=b.rank at same
  apply propext
  have sameBit : bit (number a) a.rank=bit (number b) b.rank := congrArg Fin.val f
  rw [detected,detected,sameBit,same]

theorem exists_visit (m : ℕ) (a : Reading) :
    Permits (reading m) blank (fun b => ∃ i, VisitRay.By (number b) 0 i) a :=
  fun b _ _ => Turn.ordinary (slot b)

/-- A calculation on the original input, with the two possible
clock pairs kept distinct. -/
theorem playback (t : ℕ) :
    let n := origin t
    let r := rank t
    let (p,i,j) := route n r (upper n r)
    p<n ∧ p%12=5 ∧ (collatzStep^[i]) n=(collatzStep^[j]) p ∧
    Reverse.oddMoves n i=Reverse.oddMoves p j := by
  obtain ⟨a,e,k⟩ := exists_reading t 0
  have back : t=slot a := by rw [slot,e,k,Turn.index];simp
  rw [back]
  change (let (p,i,j) := route (number a) (rank (slot a)) (upper (number a) (rank (slot a)))
          p<number a ∧ p%12=5 ∧ (collatzStep^[i]) (number a)=(collatzStep^[j]) p ∧
          Reverse.oddMoves (number a) i=Reverse.oddMoves p j)
  have n : number a=original a.q := (source _ _).symm
  rw [choose,length,n]
  cases h : a.high
  · have eq := (directions a).1.mpr h
    have bill := (Clocks.left (run a.split) a.exactUnit).2 eq
    have formula : (original a.q-13)/8=first a.q := by unfold original first;omega
    simp only [route,Bool.false_eq_true,if_false,formula]
    exact ⟨by unfold first original;omega,by unfold first;omega,eq,bill⟩
  · have eq := (directions a).2.mpr h
    have bill := (Clocks.right (run a.split) a.exactUnit).2 eq
    have formula : (original a.q+5)/2=second a.q := by unfold original second;omega
    simp only [route,if_true,formula]
    exact ⟨by unfold second original;omega,by unfold second;omega,eq,bill⟩

private theorem enough (a b : Reading) {m : ℕ}
    (size : 2^(a.rank+7) ∣ m) (eq : reading m b=reading m a) :
    question b ↔ question a := by
  obtain ⟨_,rankEq,num⟩ := Prod.mk.inj eq |>.imp_right (fun e => Prod.mk.inj e)
  have h : number b % (2^(a.rank+6)*2) = number a % (2^(a.rank+6)*2) := by
    rw [←pow_succ]
    rw [←Nat.mod_mod_of_dvd (number b) size,←Nat.mod_mod_of_dvd (number a) size,num]
  rw [detected,detected,rankEq,bit,bit,←Nat.mod_mul_right_div_self,
    ←Nat.mod_mul_right_div_self,h]

/-- The same supplied remainder can hide opposite choices.
The two addresses also have the same old eight-trit label. -/
private theorem twin (a : Reading) {m : ℕ} (low : ¬2^(a.rank+7)∣m) :
    ∃ b, reading m b=reading m a ∧ (question b ↔ ¬question a) := by
  have nz : m≠0 := by intro e;apply low;rw [e];exact dvd_zero _
  obtain ⟨d,w,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have le : d≤a.rank+6 := by
    by_contra! high
    apply low
    rw [e]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ high) _
  let j := a.lift + 2^(a.rise+1)*w
  let u := a.unit+2*43046721*w
  have splitEq : line a.old j=2^a.rise*u := by
    calc
      _ = line a.old a.lift+43046721*(2^(a.rise+1)*w) := by unfold line j;ring
      _ = _ := by rw [a.split,pow_succ];unfold u;ring
  let b : Reading := ⟨a.old,j,a.rise,u,splitEq,by have := a.exactUnit;unfold u;omega⟩
  have r : b.rank=a.rank := rfl
  have eq : number b = number a + 2^(a.rank+6)*(14348907*w) := by
    change origin (Turn.index a.old j)=origin (Turn.index a.old a.lift)+_
    rw [Reading.rank,show 6+a.rise+6=a.rise+12 by omega,pow_add]
    unfold origin Turn.index j
    rw [pow_succ 2 a.rise];ring
  have same : number b ≡ number a [MOD m] := by
    rw [eq,Nat.add_modEq_left_iff,e]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ le) (dvd_mul_left _ _)
  refine ⟨b,?_,?_⟩
  · rw [reading,reading,r,show number b%m=number a%m from same]
  rw [detected,detected,r,eq,bit,bit,Nat.add_mul_div_left _ _ (by positivity)]
  have := Nat.odd_iff.mp odd
  omega

/-- Exact scope of the question. m=0 denotes the complete number. -/
theorem open_iff (m : ℕ) (a : Reading) :
    OpenAt (reading m) blank question a ↔ ¬ 2^(a.rank+7) ∣ m := by
  constructor
  · intro gap size
    by_cases yes : question a
    · exact gap.1 (fun b e _ => (enough a b size e).mpr yes)
    exact gap.2 (fun b e _ h => yes ((enough a b size e).mp h))
  intro low
  obtain ⟨b,e,flip⟩ := twin a low
  exact ⟨fun yes => (flip.mp (yes b e rfl)) (yes a rfl rfl),
    fun no => no b e rfl (flip.mpr (no a rfl rfl))⟩

#print axioms playback
#print axioms open_iff
#print axioms one_bit
#print axioms exists_visit

end SwitchForkProof
