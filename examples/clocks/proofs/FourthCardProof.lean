import FourthCard
import CollatzMarks.Fourth.Short
import CollatzMarks.VisitRay.Read
import CleanPeaches.Translation.Permits

/-! Exact receipt classes under two explicitly different domains.
Both domains require checkpoint starts. The smaller one excludes the
known 77 mod 96 descent, with no assumption on the other filters. -/
namespace FourthCardProof
open FourthCard CollatzMarks Reverse MovingCut CleanPeaches.Layer
variable {n m r : ℕ}

theorem back (n t y c : ℕ) : FourthCard.search n t y c=VisitRay.check n t y c := by
  induction t generalizing y c with
  | zero => rfl
  | succ t ih => simp only [FourthCard.search,VisitRay.check,VisitRay.found,ih]

def deadline (later : Bool) : ℕ := if later then 4 else 3

theorem exact_read (mark : n%12=5) (later : Bool) :
    FourthCard.read n later=true ↔ MovingCut.By n (deadline later) := by
  change _ ↔ VisitRay.By n 12 (deadline later)
  rw [←VisitRay.read_iff]
  obtain ⟨z,a⟩ := Fourth.first_three mark
  have pos : (collatzStep^[3]) n = (3*n+1)/4 := by omega
  cases later
  · simp only [FourthCard.read,deadline,Bool.false_eq_true,↓reduceIte,VisitRay.read,a,pos,back]

  by_cases e : (collatzStep^[3]) n%2=0
  · obtain ⟨step,cost,_⟩ := VisitRay.halve e
    rw [pos] at e step
    simp only [FourthCard.read,deadline,↓reduceIte,e,VisitRay.read,
      show (collatzStep^[4]) n=_ from step,show oddMoves n 4=_ from cost,a,back]

  obtain ⟨step,cost,_⟩ := VisitRay.triple e
  rw [pos] at e step
  simp only [FourthCard.read,deadline,↓reduceIte,e,VisitRay.read,
    show (collatzStep^[4]) n=_ from step,show oddMoves n 4=_ from cost,a,back]


theorem same_four (a : n%12=5) (b : m%12=5) (r : n%1594323=m%1594323)
    (s : n%8=m%8) (same : n%96=77 ↔ m%96=77) :
    By n 4 ↔ By m 4 := by
  by_cases h : n%8=5
  · rw [Fourth.even_cut a h,Fourth.even_cut b (s.symm.trans h),same_three a b r s,same]
  have ax : n%8=1 := by clear * - a h;omega
  have bx : m%8=1 := s.symm.trans ax
  have x := Fourth.union_iff (n/12) (by clear * - ax a;omega)
  have y := Fourth.union_iff (m/12) (by clear * - bx b;omega)
  rw [show 5+12*(n/12)=n by clear * - a;omega] at x
  rw [show 5+12*(m/12)=m by clear * - b;omega] at y
  rw [←x,←y,Fourth.periodic (index_same a b r)]

theorem pick_facts (mark : n%12=5) (low : r<32) (unit : r%4=1) :
    pick n r%12=5 ∧ pick n r%1594323=n%1594323 ∧ pick n r%32=r := by
  unfold pick
  omega

theorem verdict (a : n%12=5) (b : m%12=5) (r : n%1594323=m%1594323)
    (s : n%8=m%8) (same : n%96=77 ↔ m%96=77) (later : Bool) :
    FourthCard.read n later = FourthCard.read m later := by
  apply Bool.eq_iff_iff.mpr
  rw [exact_read a,exact_read b]
  cases later
  · exact same_three a b r s
  exact same_four a b r s same

abbrev Target (wide : Bool) := {x : ℕ // x%12=5 ∧ (wide=true ∨ x%96≠77)}

variable {wide : Bool}
def record (x : Target wide) := x.val%1594323
def hit (later : Bool) (x : Target wide) := FourthCard.read x.val later
def blank (_ : Target wide) := ()

/-- The third arm adds only a yes, and only at the fourth tick. -/
theorem permits (x : Target wide) (later b : Bool) :
    Permits record blank (fun y => hit later y=b) x ↔
      FourthCard.read (pick x.val 1) later=b ∧ FourthCard.read (pick x.val 5) later=b ∧
      (wide=true → later=true → b=true) := by
  have mark := x.property.1
  obtain ⟨a,ra,ua⟩ := pick_facts mark (r:=1) (by decide) (by decide)
  obtain ⟨c,rc,uc⟩ := pick_facts mark (r:=5) (by decide) (by decide)
  have na : pick x.val 1%96≠77 := by clear * - ua;omega
  have nc : pick x.val 5%96≠77 := by clear * - uc;omega
  constructor
  · intro all
    refine ⟨all ⟨_,a,.inr na⟩ ra rfl,all ⟨_,c,.inr nc⟩ rc rfl,?_⟩
    intro broad late
    subst later
    obtain ⟨p,rp,up⟩ := pick_facts mark (r:=13) (by decide) (by decide)
    have ok := all ⟨_,p,.inl broad⟩ rp rfl
    rw [←ok]
    apply (exact_read p true).mpr
    have m : pick x.val 13%96=77 := by clear * - up p;omega
    exact (Fourth.even_cut p (by clear * - m;omega)).mpr (.inr m)
  rintro ⟨yes,no,last⟩ y eq _
  have m := y.property.1
  change y.val%1594323 = x.val%1594323 at eq
  by_cases arm : y.val%8=1
  · have same : y.val%8=pick x.val 1%8 := by clear * - arm ua;omega
    have out : y.val%96≠77 := by clear * - arm;omega
    exact (verdict m a (eq.trans ra.symm) same (iff_of_false out na) later).trans yes
  have even : y.val%8=5 := by clear * - arm m;omega
  have same : y.val%8=pick x.val 5%8 := by clear * - even uc;omega
  by_cases extra : y.val%96=77
  · have broad := y.property.2.resolve_right (not_not.mpr extra)
    cases later
    · refine Eq.trans ?_ no
      apply Bool.eq_iff_iff.mpr
      rw [hit,exact_read m,exact_read c]
      exact same_three m c (eq.trans rc.symm) same
    rw [last broad rfl]
    exact (exact_read m true).mpr ((Fourth.even_cut m even).mpr (.inr extra))
  exact (verdict m c (eq.trans rc.symm) same (iff_of_false extra nc) later).trans no

theorem exact_open (x : Target wide) (later : Bool) :
    FourthCard.split x.val later wide=true ↔
      OpenAt record blank (fun y => hit later y=true) x := by
  have neg : (fun y : Target wide => ¬hit later y=true)=(fun y => hit later y=false) :=
    by funext y; simp
  rw [OpenAt,neg,permits,permits,FourthCard.split]
  generalize FourthCard.read (pick x.val 1) later = a
  generalize FourthCard.read (pick x.val 5) later = b
  cases wide <;> cases later <;> cases a <;> cases b <;> decide

#print axioms FourthCardProof.exact_read
#print axioms FourthCardProof.permits
#print axioms FourthCardProof.exact_open
end FourthCardProof
