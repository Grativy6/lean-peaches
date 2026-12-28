import Seven
import Mathlib.Tactic

/- Room A. Strengthen the original third-step argument. The number of
   factors of seven in a difference can be read off before evaluating it. -/
namespace SevenSpacing
open Window.Seven
set_option maxHeartbeats 4000000

def add (x y : Z) : Z := (x.1+y.1,x.2+y.2)
def sc (a : ℤ) (x : Z) : Z := (a*x.1,a*x.2)

def tail7 (x : Z) : Z :=
  add (21,0) (add (sc 35 x) (add (sc 35 (pow x 2))
     (add (sc 21 (pow x 3)) (add (sc 7 (pow x 4)) (pow x 5)))))
def short7 (u : ℤ) (x y : Z) : Z :=
  add (3,0) (add (sc 5 x) (add (sc 5 (pow x 2))
    (add (sc 3 (pow x 3)) (add (pow x 4) (mul (sc (u*u) y) (pow x 3))))))

theorem binomial (x : Z) : pow (add (1,0) x) 7 =
    add (add (1,0) (sc 7 x)) (mul (mul x x) (tail7 x)) := by
  apply Prod.ext <;> simp only [tail7, add, sc, mul, pow] <;> ring

theorem factor (x y : Z) (u : ℤ) (sq : mul x x = sc (7*u*u) y) :
    tail7 x = sc 7 (short7 u x y) := by
  have eq : pow x 5 = mul (mul x x) (pow x 3) := by
    apply Prod.ext <;> simp only [pow,mul] <;> ring
  unfold tail7 short7
  rw [eq,sq]
  apply Prod.ext <;> simp only [sc,add,mul] <;> ring

theorem raise7 (u q r : ℤ) :
    ∃ a b : ℤ, pow (1+u*(3*q+7*r),u*q) 7 =
      (1+7*u*(3*q+7*r+7*a),7*u*(q+7*b)) := by
  let x : Z := (u*(3*q+7*r),u*q)
  let y : Z := (q*q+6*r*q+7*r*r,q*q+2*r*q)
  have sq : mul x x = sc (7*u*u) y := by
    apply Prod.ext <;> simp only [x,y,mul,sc] <;> ring
  let z := short7 u x y
  refine ⟨u*(mul y z).1,u*(mul y z).2,?_⟩
  rw [show (1+u*(3*q+7*r),u*q) = add (1,0) x by simp [add,x], binomial,sq,factor x y u sq]
  apply Prod.ext <;> simp only [add,mul,sc,x,z] <;> ring

theorem exactGap (m : ℕ) (pos : 0 < m) :
    ∃ u p q w : ℤ, u ≠ 0 ∧ (m:ℤ) = u*w ∧ w%7 ≠ 0 ∧ (p-3*q)%7=0 ∧
      q%7 ≠ 0 ∧ seq (3*m) = (1+u*p,u*q) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases divides : m%7=0
    · obtain ⟨u,p,q,w,hu,hw,nw,hp,hq,h⟩ := ih (m/7) (by omega) (by omega)
      obtain ⟨r,eq⟩ : ∃ r : ℤ, p=3*q+7*r := ⟨(p-3*q)/7, by omega⟩
      subst p
      obtain ⟨a,b,raised⟩ := raise7 u q r
      refine ⟨7*u,3*q+7*r+7*a,q+7*b,w,by omega,?_,nw,by omega,by omega,?_⟩
      · rw [mul_assoc,← hw]
        omega
      · rw [show 3*m=3*(m/7)*7 by omega, multiple,h,raised]
    · obtain ⟨a,b⟩ := third_step m
      refine ⟨1,(seq (3*m)).1-1,(seq (3*m)).2,m,by decide,by simp,by omega,a,by omega,?_⟩
      apply Prod.ext <;> simp

theorem direction (t : ℕ) : ((seq t).1 + 4*(seq t).2)%7 ≠ 0 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [seq]
    simp only [step]
    omega

def delta (t m : ℕ) := (seq (t+3*m)).2 - (seq t).2

theorem witness (t m : ℕ) (pos : 0 < m) :
    ∃ u w z : ℤ, u ≠ 0 ∧ (m:ℤ)=u*w ∧ delta t m=u*z ∧ w%7≠0 ∧ z%7≠0 := by
  obtain ⟨u,p,q,w,hu,hw,nw,hp,hq,h⟩ := exactGap m pos
  have dir := direction t
  unfold delta
  rw [Window.Seven.plus,h]
  obtain ⟨a,b,hpair⟩ : ∃ a b, seq t = (a,b) := ⟨_,_,rfl⟩
  rw [hpair] at dir ⊢
  refine ⟨u,w,a*q+b*p+b*q,hu,hw,?_,nw,?_⟩
  · simp only [mul]; ring
  · intro eq
    have pe : Prime (7:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have d : (7:ℤ) ∣ (a+4*b)*q := by
      rw [show (a+4*b)*q = a*q+b*p+b*q-b*(p-3*q) by ring]
      exact dvd_sub (Int.dvd_of_emod_eq_zero eq)
        (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hp) _)
    rcases pe.dvd_or_dvd d with l|r
    · exact dir (Int.emod_eq_zero_of_dvd l)
    · exact hq (Int.emod_eq_zero_of_dvd r)

theorem sameDepth (t m d : ℕ) : (7:ℤ)^d ∣ delta t m ↔ (7:ℤ)^d ∣ m := by
  by_cases pos : 0 < m
  · obtain ⟨u,w,z,_,hw,hz,nw,nz⟩ := witness t m pos
    have cancel (a : ℤ) (na : a%7≠0) : (7:ℤ)^d ∣ u*a ↔ (7:ℤ)^d ∣ u := by
      have pe : Prime (7:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      have cp := pe.coprime_iff_not_dvd.mpr (show ¬(7:ℤ) ∣ a by omega)
      exact ⟨cp.pow_left.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
    rw [hw,hz,cancel _ nz,cancel _ nw]
  · have : m=0 := by omega
    simp [this,delta]

theorem noRepeat (t m : ℕ) (pos : 0 < m) : (seq (t+3*m)).2 ≠ (seq t).2 := by
  obtain ⟨u,w,z,hu,_,hz,_,nz⟩ := witness t m pos
  intro e
  rw [delta,e,sub_self] at hz
  have := (mul_eq_zero.mp hz.symm).resolve_left hu
  omega
end SevenSpacing
