import WholeCharge

namespace Earlier
open Window.FactorGap Window.Warning Window.Beyond Window.Center
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {k n L H T b : ℕ}

def cut (L k H : ℕ) := k+(7*L/10)*H
def half (L : ℕ) := L/2+1

theorem half_room {n : ℕ} (big : 16≤n) :
    n.sqrt+1 < 2^(half (n.log2+1)) := by
  let r := n.sqrt
  have early : 4≤r := by
    by_contra! h
    unfold r at h
    rw [Nat.sqrt_lt] at h;omega
  have prior : (n.sqrt+1)^2 < 2*n := by
    have low : r*r≤n := Nat.sqrt_le n
    change (r+1)^2<_
    nlinarith
  apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul]
  have e : n.log2+1+1≤half (n.log2+1)*2 := by unfold half;omega
  have z := Nat.pow_le_pow_right (by decide : 0<2) e
  rw [pow_succ' 2 (n.log2+1)] at z
  exact prior.trans_le ((Nat.mul_le_mul_left _ Nat.lt_log2_self.le).trans z)

theorem room (sc : Scale n L H) (big : 512≤L) (k : ℕ) :
    25*(half L*(n/cut L k H)) ≤ 18*H := by
  have h : 25*half L≤18*(7*L/10) := by unfold half;omega
  apply Nat.le_of_mul_le_mul_right _ sc.positive
  calc
    _ = 25*half L*(H*(n/cut L k H)) := by ring
    _ ≤ 18*(7*L/10)*(H*(n/cut L k H)) := Nat.mul_le_mul_right _ h
    _ = 18*((7*L/10)*H*(n/cut L k H)) := by ring
    _ ≤ 18*(cut L k H*(n/cut L k H)) :=
       Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    _ ≤ 18*n := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
    _ ≤ _ := (Nat.mul_le_mul_left 18 sc.cover).trans_eq (by ring)

theorem estimate (sc : Scale n L H) (ok : Later k n b)
    (tau : ∀ m≤n, m.divisors.card≤T) (low : toll L T*toll L T≤H)
    (long : 512≤L) (fit : H<2^(half L)) (wide : 8*H≤k) :
    ∃ a, n.choose k≤2^a ∧ 200*a ≤ 475*k+1168*(L*H) := by
  let Q := cut L k H
  let D := toll L T
  have more : k≤Q := Nat.le_add_right _ _
  have pay := charge_bound ok more D sc.cover fit
    ((Nat.div_le_self n Q).trans_lt sc.bits) tau
  have fraction := room sc long k
  have reduced : 25*(H+bill n k b Q D) ≤ 111*H+25*(T*(L*(k/(D+1)))) := by
    unfold Q at *
    omega
  have repeated := Nat.mul_le_mul_left L reduced
  rw [mul_left_comm L 25,mul_add L (111*H),mul_left_comm L 111,mul_left_comm L 25] at repeated
  have remainder : 4*(L*(T*(L*(k/(D+1)))))≤k := last_fee _ _ _
  have thin : 8*triangle D≤k :=
    (Nat.mul_le_mul_left _ ((small_triangle D).trans low)).trans wide
  have width : 10*Q≤10*k+7*(L*H) := by
    have h := Nat.div_mul_le_self (7*L) 10
    have z := Nat.mul_le_mul_right H h
    unfold Q cut
    nlinarith only [z]
  refine ⟨_,obstruction ok more D sc.cover sc.bits,?_⟩
  omega

theorem place (sc : Scale n L H) (long : 512≤L)
    (width : k^2<241*n) : 2^((L-9)/2)*k ≤ n := by
  let t := (L-9)/2
  have e : 2*t+9≤L := by unfold t;omega
  have pow := (Nat.pow_le_pow_right (by decide : 0<2) e).trans sc.tight
  rw [mul_comm 2 t,pow_add,pow_mul] at pow
  have scaled : (2^t)^2*241 ≤ n := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [mul_pow]
  calc
    _ ≤ (2^t)^2*(241*n) := Nat.mul_le_mul_left _ width.le
    _ = (2^t)^2*241*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ scaled
    _ = n^2 := (pow_two _).symm

/-- Keep the count of row bits until the very end. -/
def second (k n : ℕ) :=
  let L := n.log2+1
  100*(L*k) ≤ 1275*k + 1168*(L*(n.sqrt+1))

theorem pass_again (pos : 0<k) (hit : Extra n k) (later : n≠2*k+1)
    (long : 2^511≤n) : second k n := by
  have len : 512 ≤ n.log2+1 := by
    have := (Nat.le_log2 (by omega : n≠0)).mpr long;omega
  have top := price long (passes pos hit later long)
  unfold second
  by_cases small : k<8*(n.sqrt+1)
  · have := Nat.mul_le_mul_left (n.log2+1) small.le
    rw [mul_left_comm _ 8] at this
    omega
  have root : 4≤n.sqrt := by
    by_contra! bad
    rw [Nat.sqrt_lt] at bad;omega
  have after := (after_halfway k n pos hit).resolve_left later
  obtain ⟨_,b,h⟩ := (power_iff _ _).mp hit
  have ok := Later.of_power (by omega : 16≤k) (by omega : 3*k<n) h
  have sc := use_scale n (by omega)
  obtain ⟨T,ct,tau⟩ := available n
  obtain ⟨a,e,hi⟩ := estimate sc ok tau (pay_long sc len ct) len (half_room (by omega)) (by omega)
  have lower := wide_floor (by omega : 20≤k) (by omega) (place sc len top) e
  have z := Nat.mul_le_mul_right k (by omega : n.log2+1 ≤ 2*((n.log2+1-9)/2+1)+8)
  rw [add_mul _ 8, mul_assoc] at z
  omega

theorem smaller (long : 2^511≤n) (bound : second k n) : k^2 < 144*n := by
  let L := n.log2+1
  have len : 512 ≤ L := by
    have := (Nat.le_log2 (by omega : n≠0)).mpr long
    unfold L;omega
  change 100*(L*k) ≤ 1275*k + 1168*(L*(n.sqrt+1)) at bound
  have take : 49925*k ≤ 598016*(n.sqrt+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<L by omega)
    have := Nat.mul_le_mul_right k len
    rw [mul_left_comm L 49925,mul_left_comm L 598016]
    omega
  have big : 2048 ≤ n.sqrt := by
    by_contra! lo
    rw [Nat.sqrt_lt] at lo;omega
  have under : k<12*n.sqrt := by omega
  have left := Nat.pow_lt_pow_left under (by decide : 2≠0)
  rw [mul_pow,pow_two n.sqrt] at left
  exact left.trans_le (Nat.mul_le_mul_left _ (Nat.sqrt_le n))

def uniformAgain (C : ℕ) := ∀ k n, 2^511≤n → second k n → k^2<C*n

theorem exactAgain (C : ℕ) : uniformAgain C ↔ 144≤C := by
  constructor
  · intro rule
    let t := 3*2^254
    let x := (299*t)/25
    have big : 2^511≤t*t := by unfold t;decide +kernel
    have height : (t*t).log2=511 := by unfold t;decide +kernel
    have check : second x (t*t) := by
      unfold second
      rw [height,Nat.sqrt_eq]
      unfold x t
      decide +kernel
    have lower : 143*(t*t)≤x^2 := by unfold x t;decide +kernel
    by_contra! low
    exact (rule x _ big check).not_ge ((Nat.mul_le_mul_right _ (by omega : C≤143)).trans lower)
  · exact fun high _ _ long step => (smaller long step).trans_le (Nat.mul_le_mul_right _ high)

theorem improved (pos : 0<k) (hit : Extra n k) (later : n≠2*k+1)
    (long : 2^511≤n) : k^2<144*n :=
  smaller long (pass_again pos hit later long)

end Earlier
