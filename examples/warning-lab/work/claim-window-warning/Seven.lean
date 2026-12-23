/- Integer-pair proof for the two-change case. The coordinates represent
   a + b*t with t^2 = t - 2. No factorization theorem is assumed. -/
namespace Window.Seven
abbrev Z := Int × Int
def mul (p q : Z) : Z := (p.1*q.1 - 2*p.2*q.2, p.1*q.2+p.2*q.1+p.2*q.2)
def step (p : Z) : Z := (-2*p.2, p.1+p.2)
def seq : Nat → Z
  | 0 => (1,0)
  | n+1 => step (seq n)

theorem plus (n m : Nat) : seq (n+m) = mul (seq n) (seq m) := by
  induction m with
  | zero => simp [seq, mul]
  | succ m h =>
    rw [Nat.add_succ,seq,h,seq]
    apply Prod.ext <;> simp only [step,mul] <;> grind

-- Divide by t. An odd sum of coordinates and even norm force a even.
theorem descend (e : Nat) (a b : Int)
    (odd : (a+b)%2=1) (h : a*(a+b)+2*b*b=2^e) :
    seq e = (a,b) ∨ seq e = (-a,-b) := by
  induction e generalizing a b with
  | zero =>
    have square : (2*a+b)*(2*a+b)+7*(b*b)=4 := by grind
    have pos : 0 ≤ (2*a+b)*(2*a+b) := by
      by_cases ge : 0 ≤ 2*a+b
      · exact Int.mul_nonneg ge ge
      have ne : 0 ≤ -(2*a+b) := by omega
      have bound := Int.mul_nonneg ne ne
      rw [Int.neg_mul_neg] at bound
      exact bound
    have zb : b=0 := by
      by_cases h1 : b ≥ 1
      · have bound := Int.mul_self_le_mul_self (a:=1) (by decide) h1
        omega
      by_cases h2 : -b ≥ 1
      · have bound := Int.mul_self_le_mul_self (a:=1) (by decide) h2
        rw [Int.neg_mul_neg] at bound
        omega
      omega
    subst b
    have z : (a-1)*(a+1)=0 := by grind
    rcases Int.mul_eq_zero.mp z with p|p
    · left; simp [seq]; omega
    · right; simp [seq]; omega
  | succ e ih =>
    rw [Int.pow_succ] at h
    have mod : (a*(a+b))%2=0 := by
      have dbl : 2*b*b=2*(b*b) := by grind
      rw [dbl] at h
      omega
    rw [Int.mul_emod,odd,Int.mul_one,Int.emod_emod] at mod
    let j := a/2
    have ae : a=2*j := by unfold j; omega
    have nextOdd : (b+j+ -j)%2=1 := by omega
    have reduced : (b+j)*(b+j+ -j)+2*(-j)*(-j)=2^e := by
      rw [ae] at h
      have rel : 2*((b+j)*(b+j+ -j)+2*(-j)*(-j))=2*j*(2*j+b)+2*b*b := by grind
      omega
    rw [seq]
    rcases ih (b+j) (-j) nextOdd reduced with s|s
    · left; rw [s]; simp [step]; omega
    · right; rw [s]; simp [step]; omega

theorem odd_term (n : Nat) : (seq (2*n+3)).1 % 4 = 2 ∧ (seq (2*n+3)).2 % 4 = 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)+3=2*n+3+1+1 by omega,seq,seq]
    simp only [step]
    omega

theorem third_step (j : Nat) :
    let p := seq (3*j)
    (p.1-1-3*p.2)%7=0 ∧ (p.2+j)%7=0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 3*(j+1)=3*j+3 by omega,plus]
    change ((mul (seq (3*j)) (-2,-1)).1-1-3*(mul (seq (3*j)) (-2,-1)).2)%7=0 ∧
      ((mul (seq (3*j)) (-2,-1)).2+↑(j+1:Nat))%7=0
    simp only [mul]
    omega

def pow (x : Z) : Nat → Z
  | 0 => (1,0)
  | n+1 => mul (pow x n) x

theorem multiple (m j : Nat) : seq (m*j) = pow (seq m) j := by
  induction j with
  | zero => simp [seq,pow]
  | succ j ih => rw [Nat.mul_succ,plus,ih,pow]

-- Expand (1+u Z)^7 with Z=(3q+7r,q). Since Z^2 is divisible by 7,
-- all terms beyond the linear one are multiples of 49u. The two
-- quotient polynomials below are checked by ring normalization.
set_option maxHeartbeats 4000000 in
private theorem lift_seven (u q r : Int) :
    ∃ a b : Int, pow (1+u*(3*q+7*r),u*q) 7 =
      (1+7*u*(3*q+7*r+7*a),7*u*(q+7*b)) := by
  refine ⟨u^1*(3*q^2 + 18*r*q + 21*r^2) +
     u^2*(5*q^3 + 105*r*q^2 + 315*r^2*q + 245*r^3) +
     u^3*(-35*q^4 + 140*r*q^3 + 1470*r^2*q^2 + 2940*r^3*q + 1715*r^4) +
     u^4*(-189*q^5 - 735*r*q^4 + 1470*r^2*q^3 + 10290*r^3*q^2 + 15435*r^4*q + 7203*r^5) +
     u^5*(-343*q^6 - 2646*r*q^5 - 5145*r^2*q^4 + 6860*r^3*q^3 + 36015*r^4*q^2 + 43218*r^5*q + 16807*r^6) +
     u^6*(-217*q^7 - 2401*r*q^6 - 9261*r^2*q^5 - 12005*r^3*q^4 + 12005*r^4*q^3 + 50421*r^5*q^2 + 50421*r^6*q + 16807*r^7),
    u^1*(3*q^2 + 6*r*q) +
     u^2*(25*q^3 + 105*r*q^2 + 105*r^2*q) +
     u^3*(105*q^4 + 700*r*q^3 + 1470*r^2*q^2 + 980*r^3*q) +
     u^4*(231*q^5 + 2205*r*q^4 + 7350*r^2*q^3 + 10290*r^3*q^2 + 5145*r^4*q) +
     u^5*(245*q^6 + 3234*r*q^5 + 15435*r^2*q^4 + 34300*r^3*q^3 + 36015*r^4*q^2 + 14406*r^5*q) +
     u^6*(91*q^7 + 1715*r*q^6 + 11319*r^2*q^5 + 36015*r^3*q^4 + 60025*r^4*q^3 + 50421*r^5*q^2 + 16807*r^6*q),?_⟩
  apply Prod.ext <;> simp only [pow,mul] <;> grind

-- Remove a common nonzero factor from the difference with (1,0).
-- The remaining direction is nonzero modulo 7.
theorem gap (m : Nat) (pos : 0 < m) :
    ∃ u p q : Int, u ≠ 0 ∧ (p-3*q)%7=0 ∧ q%7 ≠ 0 ∧
      seq (3*m) = (1+u*p,u*q) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases divides : m%7=0
    · have key : m/7*7=m := by omega
      obtain ⟨u,p,q,hu,hp,hq,old⟩ := ih (m/7) (by omega) (by omega)
      obtain ⟨r,eq⟩ : ∃ r : Int, p=3*q+7*r := ⟨(p-3*q)/7, by omega⟩
      subst p
      obtain ⟨a,b,raised⟩ := lift_seven u q r
      refine ⟨7*u,3*q+7*r+7*a,q+7*b,by omega,by omega,by omega,?_⟩
      rw [show 3*m=3*(m/7)*7 by omega, multiple,old,raised]
    · obtain ⟨a,b⟩ := third_step m
      refine ⟨1,(seq (3*m)).1-1,(seq (3*m)).2,by decide,a,by omega,?_⟩
      apply Prod.ext <;> simp <;> omega

-- The second coordinate cannot revisit -1 after the three seeds.
private theorem no_return (t m : Nat) (pos : 0 < m) (x : Int)
    (seed : seq t = (x,-1)) (which : x = -2 ∨ x = 6 ∨ x = -90) :
    (seq (t+3*m)).2 ≠ -1 := by
  obtain ⟨u,p,q,hu,hp,hq,h⟩ := gap m pos
  rw [plus,seed,h]
  intro again
  change x*(u*q)+(-1)*(1+u*p)+(-1)*(u*q) = -1 at again
  have z : u * (x*q-p-q) = 0 := by grind
  have rel := (Int.mul_eq_zero.mp z).resolve_left hu
  rcases which with rfl|rfl|rfl <;> omega

theorem eventually (e : Nat) (large : 13 < e) : (seq e).2 ≠ -1 := by
  by_cases r : e%3=0
  · have h := no_return 3 ((e-3)/3) (by omega) (-2) (by decide) (by decide)
    rwa [show 3+3*((e-3)/3)=e by omega] at h
  by_cases s : e%3=2
  · have h := no_return 5 ((e-5)/3) (by omega) 6 (by decide) (by decide)
    rwa [show 5+3*((e-5)/3)=e by omega] at h
  · have h := no_return 13 ((e-13)/3) (by omega) (-90) (by decide) (by decide)
    rwa [show 13+3*((e-13)/3)=e by omega] at h

theorem abs_one (n b : Nat) (eq : n*(n+1)+2=2^(b+1)) :
    (seq (b+1)).2=1 ∨ (seq (b+1)).2 = -1 := by
  have key : (n:Int)*((n:Int)+1)+2=2^(b+1) :=
    by
      have c := congrArg (fun y : Nat => (y : Int)) eq
      simpa using c
  by_cases even : n%2=0
  · have h := descend (b+1) n 1 (by omega) (by simpa using key)
    rcases h with h|h <;> simp [h]
  · have h := descend (b+1) (-(n:Int)-1) 1 (by omega) (by grind)
    rcases h with h|h <;> simp [h]

private theorem no_square (n y : Nat) (big : 3 ≤ n) (e : (2*n+1)*(2*n+1)+7=y*y) : False := by
  by_cases lo : y ≤ 2*n+1
  · have := Nat.mul_le_mul lo lo
    omega
  · have le : 2*n+2 ≤ y := by omega
    have order := Nat.mul_le_mul le le
    have id : (2*n+2)*(2*n+2)=(2*n+1)*(2*n+1)+4*n+3 := by grind
    omega

theorem bound (n b : Nat) (big : 3 ≤ n) (eq : n*(n+1)+2 = 2^(b+1)) :
    b+1 ≤ 13 := by
  by_cases large : 13 < b+1
  · by_cases even : (b+1)%2=0
    · let r := (b+1)/2
      have re : b+1=r+r := by unfold r; omega
      rw [re,Nat.pow_add] at eq
      exact False.elim (no_square n (2*2^r) big (by grind))
    · have odd := (odd_term ((b+1-3)/2)).2
      rw [show 2*((b+1-3)/2)+3=b+1 by omega] at odd
      have := abs_one n b eq
      have := eventually (b+1) large
      omega
  · omega

end Window.Seven

#print axioms Window.Seven.plus
#print axioms Window.Seven.descend
#print axioms Window.Seven.odd_term
#print axioms Window.Seven.third_step
#print axioms Window.Seven.multiple
#print axioms Window.Seven.gap
#print axioms Window.Seven.eventually
#print axioms Window.Seven.abs_one
#print axioms Window.Seven.bound
