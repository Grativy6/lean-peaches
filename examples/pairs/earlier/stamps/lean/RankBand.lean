import EveryTimestamp
namespace Stamp
open EveryTimestamp
variable {n k p q i : Nat} {a b r : Order n}

def before (a b : Order n) := ∀ i,i<n → a.r i≤b.r i
def inside (a b r : Order n) := before a r ∧ before r b
def allowed (a b : Order n) (k : Nat) := ∃ r, inside a b r ∧ Possible r k
def band (a b : Order n) (k : Nat) :=
  k≤n ∧ ∀ i,i<n → i+1≤b.r i+k ∧ a.r i+k≤n+i

-- Both sides of every prefix test can be checked right next to a penalty.
theorem pointwise (r : Order n) (k : Nat) : Fits r k ↔ band r r k := by
  constructor
  · intro fit
    have := fit 0 0 ⟨by omega,by omega,by intros;omega,by intros;omega⟩
    refine ⟨by omega,?_⟩
    intro i hi
    have left := fit i (r.r i) ⟨by omega,r.bound _ hi,
      fun j hj => r.sorted j i (by omega) hi,fun j hj h => r.sorted i j hj h⟩
    have right := fit (i+1) (r.r i) ⟨hi,r.bound _ hi,
      fun j hj => r.sorted j i (by omega) hi,fun j hj h => r.sorted i j (by omega) h⟩
    omega
  · rintro ⟨le,localBound⟩ p e ⟨lp,le',left,right⟩
    constructor
    · cases p with
      | zero => omega
      | succ i => have := left i (by omega);have := localBound i (by omega);omega
    · by_cases hi : p<n
      · have := right p (by omega) hi;have := localBound p hi;omega
      omega

def mix (a b : Order n) (h : before a b) (k : Nat) : Order n where
  r := fun i => if i<k then a.r i else b.r i
  bound := by
    intro i hi;split
    · exact a.bound i hi
    · exact b.bound i hi
  sorted := by
    intro i j le hi
    have one := a.sorted i j le hi
    have two := b.sorted i j le hi
    have := h j hi
    split <;> split <;> omega

theorem between (h : before a b) (k : Nat) : inside a b (mix a b h k) := by
  constructor <;> intro i hi <;> have := h i hi <;> simp only [mix] <;> split <;> omega

theorem moveBounds (box : inside a b r) (ok : Possible r k) : band a b k := by
  obtain ⟨cap,localBound⟩ := (pointwise _ _).mp ((possible_iff r k).mp ok)
  refine ⟨cap,?_⟩
  intro i hi
  have := localBound i hi
  have := box.1 i hi;have := box.2 i hi;omega

theorem fitsMix (h : before a b) (ok : band a b k) : Fits (mix a b h k) k := by
  apply (pointwise _ _).mpr
  refine ⟨ok.1,?_⟩
  intro i hi
  have := ok.2 i hi
  have := b.bound i hi
  simp only [mix];split <;> omega

theorem build (h : before a b) (ok : band a b k) :
    let r := mix a b h k
    inside a b r ∧ Matching n (shift n k) ∧ score r (shift n k)=k ∧
      ∀ i,i<n → (r.r i≤shift n k i ↔ i<k) := by
  have good := fitsMix h ok
  obtain ⟨perm,seen⟩ := shift_witness _ good
  exact ⟨between h k,perm,(sufficient _ good).2,seen⟩

theorem criterion (h : before a b) (k : Nat) : allowed a b k ↔ band a b k := by
  constructor
  · rintro ⟨r,h',u⟩;exact moveBounds h' u
  · intro yes
    exact ⟨_,between h _,(possible_iff _ k).mpr (fitsMix h yes)⟩

theorem endpoints (h : before a b) (k : Nat) :
    allowed a b k ↔ (∃ p, Possible b p ∧ p≤k) ∧ (∃ q, Possible a q ∧ k≤q) := by
  rw [criterion h]
  constructor
  · rintro ⟨cap,localBound⟩
    obtain ⟨hi⟩ := peak_exists a
    obtain ⟨lo⟩ := peak_exists b
    have base (t : Order n) (w : Peaks t) : least w≤most w := by
      have := width_eq w;omega
    constructor
    · have lower : least lo≤k := by
        have top := lo.top
        unfold least
        by_cases p : lo.a=0
        · omega
        have lt : lo.a-1<n := by have := top.1;omega
        have := top.2.2.1 (lo.a-1) (by omega)
        have := (localBound _ lt).1
        omega
      exact ⟨_,(interval_iff lo _).mpr ⟨Nat.le_refl _,base _ lo⟩,lower⟩
    · have upper : k≤most hi := by
        have bot := hi.bot
        unfold most
        by_cases p : hi.p<n
        · have := bot.2.2.2 hi.p (Nat.le_refl _) p
          have := (localBound _ p).2;omega
        have := bot.2.1;omega
      exact ⟨_,(interval_iff hi _).mpr ⟨base _ hi,Nat.le_refl _⟩,upper⟩
  · rintro ⟨⟨p,left,le⟩,⟨q,right,ge⟩⟩
    obtain ⟨_,l⟩ := (pointwise _ _).mp ((possible_iff _ _).mp left)
    obtain ⟨cap,r⟩ := (pointwise _ _).mp ((possible_iff _ _).mp right)
    refine ⟨by omega,fun i hi => ?_⟩
    have := l i hi;have := r i hi;omega

theorem interval (h : before a b) (lo : allowed a b p) (hi : allowed a b q)
    (le : p≤k) (ge : k≤q) : allowed a b k := by
  obtain ⟨z,left,l⟩ := ((endpoints h p).mp lo).1
  obtain ⟨w,right,u⟩ := ((endpoints h q).mp hi).2
  exact (endpoints h k).mpr ⟨⟨z,left,Nat.le_trans l le⟩,⟨w,right,Nat.le_trans ge u⟩⟩
end Stamp
