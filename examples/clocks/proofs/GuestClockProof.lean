import GuestClock
import GuestClient
import CleanPeaches.Translation.Permits

/-! A check of the reader's domain, the reported arrival time
and all reported triples. The final two theorems compare knowing
the first clock with knowing the number of visitors. -/
namespace GuestClockProof
open CollatzMarks FourGuests Beyond GuestClient GuestClock CleanPeaches.Layer
variable {n k u v d : ℕ}

theorem unpack_odd (odd : u%2=1) (k : ℕ) : unpack (8^k*u)=(k,u) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,unpack,if_neg (by omega)]
  | succ k ih =>
    have eq : 8^(k+1)*u=8*(8^k*u) := by ring
    have pos : 0<u := by omega
    rw [eq,unpack,if_pos (by constructor <;> first | positivity | omega),
      Nat.mul_div_cancel_left _ (by decide : 0<8),ih]

theorem domain :
    identify n=some (k,u) ↔ ∃ v, Row n k u v := by
  constructor
  · unfold identify
    obtain ⟨a,b,eq⟩ : ∃ a b, unpack (n+5)=(a,b) := ⟨_,_,rfl⟩
    rw [eq]
    dsimp
    split
    · rename_i tests
      intro yes
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj yes)
      exact row tests.1 (by rw [pow_mul];exact tests.2.1) tests.2.2
    simp
  rintro ⟨v,c⟩
  have src : n+5=8^k*u := by rw [c.source,pow_mul];rfl
  have par := c.lines.2.1
  have mark : 9^k*u%16=15 := by
    have h := c.phase
    rw [pow_mul,show 3^2=9 by decide] at h
    have := c.par
    omega
  simp only [identify,src,unpack_odd (by omega : u%2=1),mark,c.big,and_self,if_true]

theorem verified (inside : identify n=some (k,u)) (lim : d≤1) :
    exactReport n d (report n k u d).1 (report n k u d).2 := by
  obtain ⟨v,c⟩ := domain.mp inside
  have eq : (9^k*u-7)/8=v := by
    have h := c.phase
    rw [pow_mul,show 3^2=9 by decide] at h
    omega
  by_cases zero : d=1 ∧ n%3=2
  · obtain ⟨rfl,tag⟩ := zero
    simpa [report,tag] using early c tag
  have tag : n%3^d≤1 := by interval_cases d <;> norm_num <;> omega
  have out : report n k u d=(5*k+4,allVisits n k v d) := by
    rw [report,if_neg zero]
    simp only [eq,allVisits,quick,roster,base,guest,start,side]
  rw [out]
  exact late c lim tag

structure Seat (k : ℕ) where
  n : ℕ
  u : ℕ
  v : ℕ
  row : Row n k u v
  tag : n%3≤1

def bits (r : ℕ) (x : Seat k) := x.n%2^r
def history (x : Seat k) := fun i => Clear x.n 1 i
def fifth (x : Seat k) := (report x.n k x.u 1).2.length=5

theorem time_safe (x : Seat k) (r : ℕ) :
    Permits (bits r) history (fun y => ∀ i, Clear y.n 1 i ↔ i<5*k+4) x := by
  intro y _ _
  exact y.row.first (by rw [pow_one];exact y.tag)

theorem fifth_iff (x : Seat k) (hi : 18≤k) : fifth x ↔ x.n%3=1 := by
  have tag := x.tag
  have read : report x.n k x.u 1=(5*k+4,roster x.n k 1) := by
    simp [report,roster,base,guest,start,show x.n%3≠2 by omega,show ¬k<18 by omega,
      show ¬k<12 by omega,show ¬k<16 by omega]
  rw [fifth,read]
  change (roster x.n k 1).length=5 ↔ _
  rw [FourGuests.count]
  split <;> omega

theorem unresolved (x : Seat k) (hi : 18≤k) (r : ℕ) : OpenAt (bits r) history fifth x := by
  obtain ⟨z,_,left,z0,_,s,t,cz⟩ := x.row.copy (by decide : 0<1) r 0 x.n
  obtain ⟨w,_,right,w1,_,a,b,cw⟩ := x.row.copy (by decide : 0<1) r 1 x.n
  norm_num at z0 w1
  let no : Seat k := ⟨z,s,t,cz,by omega⟩
  let yes : Seat k := ⟨w,a,b,cw,by omega⟩
  have clock (q : Seat k) : history q=history x := by
    funext j
    exact propext ((q.row.first (by rw [pow_one];exact q.tag) j).trans
      (x.row.first (by rw [pow_one];exact x.tag) j).symm)
  exact ⟨fun forced => (show z%3≠1 by omega) ((fifth_iff no hi).mp (forced no left (clock no))),
    fun absent => absent yes right (clock yes) ((fifth_iff yes hi).mpr w1)⟩

#print axioms GuestClockProof.verified
#print axioms GuestClockProof.unresolved

end GuestClockProof
