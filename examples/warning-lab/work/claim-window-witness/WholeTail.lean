import Necessity
namespace Window.Witness
open Window.Difference

-- For a fixed positive pair of slopes p,q, the comparison at scale t
-- costs at most price*t + setup, before paying for the far position.
def setup (k q : ℕ) := 2*k*q+4
def offset (k a q : ℕ) := setup k q+a*(k-1)
def margin (k u a p q : ℕ) :=
  a*(2*q*p) - (price k u p q + a*(2*p*p))
def speed (k e u a p q : ℕ) := e*margin k u a p q-price k u p q
def intercept (k u a p q : ℕ) :=
  price k u p q*(offset k a q+margin k u a p q)+
    margin k u a p q*(setup k q+cost k)

def start (k e u a p q : ℕ) :=
  intercept k u a p q / speed k e u a p q + 1
def turns (k u a p q v : ℕ) :=
  (v+offset k a q)/margin k u a p q + 1

variable {k e u a p q v t : ℕ}

theorem usable (h : Gain k e u a p q) :
    margin k u a p q + (price k u p q + a*(2*p*p)) = a*(2*q*p) ∧
    price k u p q < e*margin k u a p q := by
  have bigger : price k u p q + a*(2*p*p) < a*(2*q*p) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=e)
    unfold Gain at h
    nlinarith only [h,Nat.zero_le (price k u p q)]
  have eq := Nat.sub_add_cancel bigger.le
  refine ⟨eq,?_⟩
  have f := congrArg (fun h => e*h) eq
  unfold Gain at h
  unfold margin
  nlinarith only [f,h]

theorem choose_turns (h : Gain k e u a p q) (hv : start k e u a p q ≤ v) :
    let t := turns k u a p q v
    0<t ∧ price k u p q*t+setup k q+cost k≤e*v ∧
      v+offset k a q ≤ t*margin k u a p q := by
  let M := margin k u a p q
  let S := speed k e u a p q
  let D := price k u p q
  let I := intercept k u a p q
  have pay : D<e*M := (usable h).2
  have mpos : 0<M := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt pay)
  have spos : 0<S := Nat.sub_pos_of_lt pay
  have le : I < v*S := (Nat.div_lt_iff_lt_mul spos).mp hv
  have s : S + D = e*M := Nat.sub_add_cancel pay.le
  intro t
  have l : t*M ≤ v+offset k a q+M := by
    unfold t turns
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ mpos
    have a1 := Nat.mul_le_mul_left D l
    have a2 := congrArg (fun n => v*n) s
    change D*(offset k a q+M)+M*(setup k q+cost k)<v*S at le
    change (D*t+setup k q+cost k)*M≤e*v*M
    nlinarith only [a1,a2,le]
  · change v+offset k a q ≤ t*M
    exact le_of_lt ((Nat.div_lt_iff_lt_mul mpos).mp (Nat.lt_succ_self _))

def degreeCount (k p q t : ℕ) := p*(k*q+p)*t
def listBits (k p q t : ℕ) := k*q*(entry k*(k*q+p)*t+2)+1

theorem pay_at_scale (pp : 0<p) (qq : p<q) (pt : 0<t)
    (late : price k u p q*t+setup k q+cost k≤e*v)
    (same : v+offset k a q ≤ t*margin k u a p q) (h : Gain k e u a p q) :
    Fits k e u a v (2*q*p*t) (2*p*p*t) (degreeCount k p q t-1) (listBits k p q t) := by
  have qp : 0<q := by omega
  have cpos : 0<degreeCount k p q t := by unfold degreeCount;positivity
  have z := Nat.sub_add_cancel cpos
  have costBound : base u (degreeCount k p q t-1) (listBits k p q t) ≤
      price k u p q*t+setup k q := by
    apply le_trans (b:=degreeCount k p q t*(u+3)+listBits k p q t+3)
    · unfold base
      gcongr
      omega
    · unfold listBits degreeCount price setup
      exact le_of_eq (by ring)
  constructor
  · positivity
  · rw [z];unfold degreeCount;ring
  · rw [z]
    unfold degreeCount listBits
    have g : 0<2*p*p*t := by positivity
    have enough := Nat.le_mul_of_pos_left (4*k*q*p*t) pp
    nlinarith only [g,enough]
  · exact (Nat.add_le_add_right costBound _).trans late
  · have g := congrArg (fun i => t*i) (usable h).1
    unfold offset at same
    nlinarith only [costBound,g,same]

theorem sufficient (h : Gain k e u a p q) (hv : start k e u a p q ≤ v) :
    Possible k e u a v := by
  obtain ⟨pp,qq⟩ := gain_pos h
  obtain ⟨pt,late,same⟩ := choose_turns h hv
  exact ⟨_,_,_,_,pay_at_scale pp qq pt late same h⟩

end Window.Witness
