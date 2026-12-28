import CompareTail

/-! A full binary prefix of sixteen fair choices is available for free.
Paths may ask for further independent fair bits. Every leaf is retained. -/
namespace FairTail
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

abbrev Replies := List (Fin 2) → Bool
inductive Tree
  | tip (answer : Bool)
  | ask (low high : Tree)
open Tree

def height : Tree → Nat
  | tip _ => 0
  | ask a b => max (height a) (height b) + 1
def score (f : Replies) (d : Nat) := Pascal.tally d (fun w => if f w then 1 else 0)
def run : Tree → Replies
  | tip b, _ => b
  | ask _ _, [] => false
  | ask a b, x::w => if x.val = 0 then run a w else run b w
def yes : Tree → Nat → Nat
  | tip b, d => if b then 2^d else 0
  | ask _ _, 0 => 0
  | ask a b, d+1 => yes a d + yes b d
def paid (free d : Nat) := if free=0 then 2^d else 0
def charge : Tree → Nat → Nat → Nat
  | tip _, _, _ => 0
  | ask a b, free, d =>
    paid free d + (charge a (free-1) (d-1) + charge b (free-1) (d-1))
def pathBill : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, free, d => paid free d + pathBill k (free-1) (d-1)
def strand : List Bool → Tree
  | [] => tip false
  | true :: tail => ask (tip true) (strand tail)
  | false :: tail => ask (strand tail) (tip false)

def choice := strand [false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true]
def allTree (p : Tree → Prop) := ∀ t, p t
def allReply (p : Replies → Prop) := ∀ f, p f
def allD (p : Nat → Prop) := ∀ d, p d
def allC (p : Nat → Prop) := ∀ k, p k
def given (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def iffP (a b : Prop) := a ↔ b
def deny (a : Prop) := ¬ a
def eqC (a b : Nat) := a=b
def leC (a b : Nat) := a≤b
def eqD (a b : Nat) := a=b
def leD (a b : Nat) := a≤b
def grid (d : Nat) := 2^d
def price (t : Tree) (d : Nat) := charge t 16 d
def tariff (d : Nat) := 254 * 2^(d-23)
def hit := CompareTail.hit
def fourCopies (m e : Nat) := 4*m + e
def active : Tree → Nat → Nat
  | tip _, _ => 0
  | ask _ _, 0 => 1
  | ask a b, n+1 => active a n + active b n
def oneUntil (j k : Nat) := if j < k then 1 else 0

def used : Tree → Nat → List (Fin 2) → Nat
  | tip _, _, _ => 0
  | ask _ _, _, [] => 0
  | ask a b, free, x::w => (if free=0 then 1 else 0) +
      (if x.val=0 then used a (free-1) w else used b (free-1) w)
def measured (t : Tree) (free d : Nat) := Pascal.tally d (used t free)

def PureLaw : Prop :=
  allReply (fun f => deny (hit (score f 16) (grid 16)))

def TallyLaw : Prop :=
  allTree (fun t => allD (fun d => eqC (score (run t) d) (yes t d)))

def DepthLaw : Prop :=
  allD (fun d => allC (fun m => given (hit m (grid d)) (leD 23 d)))

def FirstLaw : Prop :=
  allC (fun m => iffP (hit m (grid 23)) (eqC m 301983))

def PriceLaw : Prop :=
  allTree (fun t => allD (fun d => given (leD (height t) d)
    (given (hit (yes t d) (grid d))
      (both (leD 23 (height t)) (leC (tariff d) (price t d))))))

def ExampleLaw : Prop :=
  both (eqD (height choice) 23)
    (both (eqC (yes choice 23) 301983)
      (both (hit (score (run choice) 23) (grid 23)) (eqC (price choice 23) 254)))

def MinimumLaw : Prop :=
  both (allC (fun m => allC (fun d => given (hit m d) (leC 4889 d))))
    (allC (fun m => iffP (hit m 4889) (eqC m 176)))

def NearbyLaw : Prop :=
  allC (fun m => allC (fun d => given (hit m d)
    (both (given (leC d 65536) (leC d 64807))
          (given (leC 65536 d) (leC 66446 d)))))

def EndpointsLaw : Prop :=
  both (hit 2333 64807) (hit 2392 66446)

def SpareLaw : Prop :=
  allC (fun m => allC (fun e => given (leC e 1)
    (iffP (hit (fourCopies m e) 262145) (both (eqC m 2359) (eqC e 1)))))

def SpineLaw : Prop :=
  allTree (fun t => allD (fun d => given (leD (height t) d)
    (given (hit (yes t d) (grid d)) (given (eqC (price t d) (tariff d))
      (allD (fun j => given (leD 16 j) (eqC (active t j) (oneUntil j 23))))))))

def ReadingLaw : Prop :=
  allTree (fun t => allD (fun f => allD (fun d => given (leD (height t) d)
    (eqC (measured t f d) (charge t f d)))))

def ReceiptLaw : Prop :=
  eqC (measured choice 16 23) 254

def QuotaLaw : Prop :=
  allTree (fun t => allD (fun d => given (leD (height t) d)
    (given (hit (yes t d) (grid d)) (given (eqC (price t d) (tariff d))
      (both (eqD (height t) 23) (both (eqC (yes t 16) 2359)
        (eqC (yes t 23) 301983)))))))

theorem pure_law : PureLaw := by
  intro f
  exact CompareTail.any_decision f

theorem pair_sum (f : Fin 2 → Nat) : Counts.total f = f 0 + f 1 := by
  unfold Counts.total
  rw [show List.finRange 2 = [0,1] by decide]
  simp

theorem tally_law : TallyLaw := by
  intro t d
  change Pascal.tally d (fun w => if run t w then 1 else 0) = yes t d
  induction t generalizing d with
  | tip b => cases b <;> simp [run,yes,Pascal.all]
  | ask a b ha hb =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [Pascal.tally,pair_sum,yes]
      change Pascal.tally d (fun w => if run a w then 1 else 0) +
        Pascal.tally d (fun w => if run b w then 1 else 0) = _
      rw [ha,hb]

theorem depth_law : DepthLaw := by
  intro d m h
  exact CompareTail.no_below_23 h

theorem first_law : FirstLaw := by
  intro m
  constructor
  · intro h
    change CompareTail.hit m (2^23) at h
    unfold CompareTail.hit at h
    change m = 301983
    omega
  · rintro rfl
    exact CompareTail.grid_23

theorem padded (t : Tree) (d b : Nat) (h : height t ≤ d) :
    yes t (d+b) = yes t d * 2^b := by
  induction t generalizing d with
  | tip a => cases a <;> simp [yes,Nat.pow_add]
  | ask a z ha hz =>
    cases d with
    | zero => simp [height] at h
    | succ d =>
      simp only [height,Nat.succ_le_succ_iff,Nat.max_le] at h
      rw [show d+1+b=d+b+1 by omega,yes,yes,ha d h.1,hz d h.2,Nat.add_mul]

theorem reduce_hit {m d factor : Nat} (p : 0 < factor)
    (h : CompareTail.hit (m*factor) (d*factor)) : CompareTail.hit m d := by
  obtain ⟨pos,l,u⟩ := h
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at l u
  exact ⟨Nat.pos_of_mul_pos_right pos,
    Nat.le_of_mul_le_mul_right l p, Nat.le_of_mul_le_mul_right u p⟩

theorem one_path {t : Tree} {k : Nat} (deep : k ≤ height t) (free d : Nat) :
    pathBill k free d ≤ charge t free d := by
  induction k generalizing t free d with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases t with
    | tip b => simp [height] at deep
    | ask a b =>
      rw [pathBill,charge]
      apply Nat.add_le_add_left
      simp only [height,Nat.succ_le_succ_iff,Nat.max_def] at deep
      split at deep
      · exact Nat.le_trans (ih deep _ _) (Nat.le_add_left _ _)
      · exact Nat.le_trans (ih deep _ _) (Nat.le_add_right _ _)

theorem charge_pad (k free d b : Nat) (l : k ≤ d) :
    pathBill k free (d+b) = pathBill k free d * 2^b := by
  induction k generalizing d free with
  | zero => simp [pathBill]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [pathBill,pathBill,show d+1+b-1=d+b by omega,ih (free-1) d (by omega),
          Nat.add_sub_cancel, Nat.add_mul]
      unfold paid
      split <;> simp [Nat.pow_add]

theorem price_law : PriceLaw := by
  intro t d fits h
  change height t ≤ d at fits
  change CompareTail.hit (yes t d) (2^d) at h
  have a : 23 ≤ height t := by
    obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le fits
    rw [e,padded t (height t) b (Nat.le_refl _),Nat.pow_add] at h
    exact CompareTail.no_below_23 (reduce_hit (Nat.pow_pos (by decide)) h)
  refine ⟨a,?_⟩
  change 254*2^(d-23) ≤ charge t 16 d
  apply Nat.le_trans _ (one_path a 16 d)
  have E := charge_pad 23 16 23 (d-23) (Nat.le_refl _)
  rw [Nat.add_sub_of_le (Nat.le_trans a fits)] at E
  rw [E]
  exact Nat.le_refl _

theorem example_law : ExampleLaw := by
  have s : score (run choice) 23 = yes choice 23 := tally_law choice 23
  have c : yes choice 23 = 301983 := by decide +kernel
  refine ⟨by unfold eqD; decide +kernel,c,?_,by unfold eqC; decide +kernel⟩
  rw [s,c]
  exact CompareTail.grid_23

theorem minimum_law : MinimumLaw := by
  exact ⟨CompareTail.minimum, CompareTail.equality⟩

theorem nearby_law : NearbyLaw := by
  intro m d h
  change CompareTail.hit m d at h
  unfold CompareTail.hit at h
  change (d ≤ 65536 → d ≤ 64807) ∧ (65536 ≤ d → 66446 ≤ d)
  constructor
  · intro u
    by_cases l : d ≤ 64807
    · exact l
    have e : 9*d=250*m+13 := by omega
    omega
  · intro l
    by_cases u : 66446 ≤ d
    · exact u
    have e : 9*d=250*m+14 := by omega
    omega

theorem endpoints_law : EndpointsLaw := by
  unfold EndpointsLaw both hit CompareTail.hit
  decide +kernel

theorem spare_law : SpareLaw := by
  intro m e he
  change e ≤ 1 at he
  change CompareTail.hit (4*m+e) 262145 ↔ m=2359 ∧ e=1
  unfold CompareTail.hit
  omega

/-- No paid questions anywhere in this subtree. -/
theorem dry (j : Nat) {t : Tree} {free d : Nat} (p : free ≤ j)
    (z : charge t free d = 0) : active t j = 0 := by
  induction j generalizing t free d with
  | zero =>
    cases t with
    | tip _ => rfl
    | ask a b =>
      rw [charge,paid,ite_eq_left (show free=0 by omega)] at z
      have h : 0 < 2^d := Nat.pow_pos (by decide)
      omega
  | succ j ih =>
    cases t with
    | tip _ => rfl
    | ask a b =>
      rw [charge] at z
      have x : charge a (free-1) (d-1) = 0 := by omega
      have y : charge b (free-1) (d-1) = 0 := by omega
      rw [active,ih (by omega) x,ih (by omega) y]

theorem spine (k : Nat) {t : Tree} {free d : Nat} (deep : k ≤ height t)
    (cheap : charge t free d = pathBill k free d) (j : Nat) (p : free ≤ j) :
    active t j = oneUntil j k := by
  induction k generalizing t free d j with
  | zero =>
    rw [pathBill] at cheap
    rw [dry j p cheap]
    simp [oneUntil]
  | succ k ih =>
    cases t with
    | tip b => simp [height] at deep
    | ask a b =>
      cases j with
      | zero => rfl
      | succ j =>
        rw [charge,pathBill] at cheap
        simp only [height,Nat.succ_le_succ_iff,Nat.max_def] at deep
        have le : free-1 ≤ j := by omega
        have same : oneUntil (j+1) (k+1) = oneUntil j k := by simp [oneUntil]
        rw [active,same]
        split at deep
        · have bill := one_path deep (free-1) (d-1)
          have x : charge a (free-1) (d-1) = 0 := by omega
          have y : charge b (free-1) (d-1) = pathBill k (free-1) (d-1) := by omega
          rw [dry j le x,Nat.zero_add]
          exact ih deep y j le
        · have bill := one_path deep (free-1) (d-1)
          have x : charge b (free-1) (d-1) = 0 := by omega
          have y : charge a (free-1) (d-1) = pathBill k (free-1) (d-1) := by omega
          rw [dry j le x,Nat.add_zero]
          exact ih deep y j le

theorem spine_law : SpineLaw := by
  intro t d fits h cheap j lo
  have deep : 23 ≤ height t := (price_law t d fits h).1
  have hd : 23 ≤ d := Nat.le_trans deep fits
  have E := charge_pad 23 16 23 (d-23) (Nat.le_refl _)
  rw [Nat.add_sub_of_le hd] at E
  have c : charge t 16 d = pathBill 23 16 d := by
    rw [E]
    exact cheap
  exact spine 23 deep c j lo

theorem reading_law : ReadingLaw := by
  intro t free d ok
  change height t ≤ d at ok
  change Pascal.tally d (used t free) = charge t free d
  induction t generalizing free d with
  | tip b =>
    have z : used (tip b) free = fun _ => 0 := by funext w; simp [used]
    rw [z,Pascal.all,Nat.mul_zero,charge]
  | ask a b ha hb =>
    cases d with
    | zero => simp [height] at ok
    | succ d =>
      simp only [height,Nat.succ_le_succ_iff,Nat.max_le] at ok
      rw [Pascal.tally,pair_sum]
      let c := if free=0 then 1 else 0
      change Pascal.tally d (fun w => c + used a (free-1) w) +
        Pascal.tally d (fun w => c + used b (free-1) w) = _
      rw [Readings.add,Readings.add,Pascal.all,
          ha (free-1) d ok.1,hb (free-1) d ok.2, charge,Nat.add_sub_cancel]
      unfold paid c
      split <;> simp [Nat.pow_succ] <;> omega

theorem receipt_law : ReceiptLaw := by
  have valid : height choice ≤ 23 := Nat.le_of_eq example_law.1
  exact (show measured choice 16 23 = charge choice 16 23 from reading_law choice 16 23 valid).trans
    example_law.2.2.2

theorem finished {t : Tree} {k : Nat} (z : active t k=0) : height t ≤ k := by
  induction t generalizing k with
  | tip _ => exact Nat.zero_le _
  | ask a b ha hb =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [active] at z
      have A := ha (k:=k) (by omega)
      have B := hb (k:=k) (by omega)
      rw [height,Nat.max_def]
      split <;> omega

theorem total_bound (t : Tree) (n : Nat) : yes t n ≤ 2^n := by
  induction t generalizing n with
  | tip b => cases b <;> simp [yes]
  | ask a b ha hb =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      rw [yes,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ha _) (hb _)

theorem interval (t : Tree) (k n : Nat) :
    yes t k * 2^n ≤ yes t (k+n) ∧
    yes t (k+n) ≤ (yes t k + active t k) * 2^n := by
  induction t generalizing k with
  | tip b => cases b <;> simp [yes,active,Nat.pow_add]
  | ask a b ha hb =>
    cases k with
    | zero =>
      rw [Nat.zero_add,yes,active]
      simpa only [Nat.zero_mul,Nat.zero_add,Nat.one_mul] using
        And.intro (Nat.zero_le _) (total_bound (ask a b) n)
    | succ k =>
      have A := ha k
      have B := hb k
      rw [show k+1+n=k+n+1 by omega,yes,yes,active,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
      rw [Nat.add_mul] at A B
      omega

theorem quota_law : QuotaLaw := by
  intro t d l h c
  have deep : 23 ≤ height t := (price_law t d l h).1
  have turn : active t 16 = 1 := spine_law t d l h c 16 (by unfold leD; decide)
  have gone : active t 23 = 0 := spine_law t d l h c 23 (by unfold leD; decide)
  have e := Nat.le_antisymm (finished gone) deep
  change height t ≤ d at l
  change CompareTail.hit (yes t d) (2^d) at h
  have exact23 : yes t 23 = 301983 := by
    obtain ⟨b,eq⟩ := Nat.exists_eq_add_of_le (show 23 ≤ d by omega)
    rw [eq,padded t 23 b (Nat.le_of_eq e),Nat.pow_add] at h
    exact (first_law _).mp (reduce_hit (Nat.pow_pos (by decide)) h)
  have A := interval t 16 7
  change yes t 16 * 128 ≤ yes t 23 ∧ yes t 23 ≤ (yes t 16 + active t 16) * 128 at A
  exact ⟨e, show yes t 16 = 2359 by omega, exact23⟩

end FairTail
