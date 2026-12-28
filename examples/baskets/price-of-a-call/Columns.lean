import Calibration

namespace Calls
open RunNames Retired Parcel OneStep

def anyN (p : Nat → Prop) := ∃ x, p x
def col (f : Panel) (i : Nat) : Seen := fun t => f t i
def paid : Nat → Seen → Nat
  | 0,_ => 0
  | n+1,q => paid n (tail q) + if q 0 then 1 else 0
def box : Nat → Seen → Seen → Rule
  | 0,_,_,_ => 1
  | n+1,q,v,s => if q 0 && !(v 0 == s 0) then 0 else box n (tail q) (tail v) (tail s)
def cost (n : Nat) (q : Panel) (i : Nat) := paid n (col q i)
def bucket (n : Nat) (f q : Panel) (i : Nat) := box n (col q i) (col f i)
def total (n : Nat) (q : Panel) (a : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => total n q a r + cost n q (a+r)
def extent (n : Nat) (f q : Panel) (a : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => extent n f q a r + mass n (bucket n f q (a+r))
def loadAt (n : Nat) (f q : Panel) (a : Nat) : Nat → Rule
  | 0,_ => 0
  | r+1,s => loadAt n f q a r s + bucket n f q (a+r) s

def Diverge : Nat → Panel → Panel → Nat → Nat → Prop :=
fun n f q i j => anyN (fun t => both (ltN t n)
  (both (eqB (q t i) lit) (both (eqB (q t j) lit) (deny (eqB (f t i) (f t j))))))

def Apart : Nat → Panel → Panel → Nat → Nat → Nat → Prop :=
fun n f q a r p => allN (fun i => implies (ltN i r)
  (both (Diverge n f q (addN a i) p)
    (allN (fun j => implies (ltN j r) (implies (neN i j)
      (Diverge n f q (addN a i) (addN a j)))))))

def VolumeLaw : Prop :=
allN (fun n => allSeen (fun q => allSeen (fun v =>
  eqN (times (power (paid n q)) (mass n (box n q v))) (power n))))

def PackingLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun a =>
  allN (fun r => allN (fun p => implies (Apart n f q a r p)
    (leN (addN (extent n f q a r) (mass n (bucket n f q p))) (power n))))))))

def ChargeLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun a =>
  allN (fun r => allN (fun p => allN (fun h => implies (Apart n f q a r p)
    (leN (times (successor h) r) (addN (total n q a r) (power h))))))))))

def BonusLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun a =>
  allN (fun r => allN (fun p => allN (fun h => allN (fun k =>
    implies (Apart n f q a r p) (implies (leN (cost n q p) k) (implies (leN k h)
      (leN (addN (times (successor h) r) (power (subN h k)))
        (addN (total n q a r) (power h)))))))))))))

theorem volume_law : VolumeLaw := by
  intro n
  change ∀ q v, power (paid n q) * mass n (box n q v) = power n
  induction n with
  | zero => intros;rfl
  | succ n ih =>
    intro q v
    have branch (b : Bool) : (fun s => box (n+1) q v (lead b s)) =
        if q 0 && !(v 0 == b) then fun _ => 0 else box n (tail q) (tail v) := by
      funext s; rw [box]; cases x : q 0 <;> cases y : v 0 <;> cases b <;> rfl
    specialize ih (tail q) (tail v)
    rw [mass,branch false,branch true,paid]
    unfold power at *
    cases q 0 <;> cases v 0 <;>
      simp [constant_mass,Nat.pow_succ,Nat.mul_add,Nat.mul_right_comm _ 2,ih] <;> omega

theorem disjoint (n : Nat) (q v q' v' s : Seen) (t : Nat)
    (lt : t<n) (x : q t=true) (y : q' t=true) (d : v t≠v' t) :
    box n q v s = 0 ∨ box n q' v' s = 0 := by
  induction n generalizing q q' v v' t s with
  | zero => omega
  | succ n ih =>
    rw [box,box]
    cases t with
    | zero =>
      rw [x,y]
      cases h : v 0 <;> cases h' : v' 0 <;> cases s 0 <;> simp_all only [Bool.true_and,Bool.not_true,Bool.not_false,Bool.false_eq_true,BEq.rfl] <;>
        first | exact .inl rfl | exact .inr rfl
    | succ t =>
      have e := ih (tail q) (tail v) (tail q') (tail v') (tail s) t (Nat.lt_of_succ_lt_succ lt) x y d
      split <;> split <;> simp_all

theorem packed (n : Nat) (f q : Panel) (a r p : Nat) (h : Apart n f q a r p) (s : Seen) :
    loadAt n f q a r s + bucket n f q p s ≤ 1 := by
  induction r generalizing p with
  | zero =>
    have lim (k : Nat) (m v u : Seen) : box k m v u ≤ 1 := by
      induction k generalizing m v u with
      | zero => exact Nat.le_refl _
      | succ k ih => rw [box];split;exact Nat.zero_le _;apply ih
    rw [loadAt,Nat.zero_add];apply lim
  | succ r ih =>
    have left : Apart n f q a r p := fun i x =>
      ⟨(h i (Nat.lt_succ_of_lt x)).1,fun j y => (h i (Nat.lt_succ_of_lt x)).2 j (Nat.lt_succ_of_lt y)⟩
    have right : Apart n f q a r (a+r) := fun i x =>
      ⟨(h i (Nat.lt_succ_of_lt x)).2 r (Nat.lt_succ_self _) (Nat.ne_of_lt x),(left i x).2⟩
    obtain ⟨t,l,x,y,d⟩ := (h r (Nat.lt_succ_self r)).1
    have e : bucket n f q (a+r) s=0 ∨ bucket n f q p s=0 :=
      disjoint n _ _ _ _ s t l x y d
    rw [loadAt]
    have aa := ih _ left
    have bb := ih _ right
    omega

theorem packing_law : PackingLaw := by
  intro n f q a r p h
  have massEq : mass n (loadAt n f q a r) = extent n f q a r := by
    clear h
    induction r with
    | zero => exact (constant_mass n 0).trans (Nat.mul_zero _)
    | succ r ih =>
      change mass n (fun s => loadAt n f q a r s + bucket n f q (a+r) s) = _
      rw [mass_add,ih,extent]
  have le := mass_ge (n:=n) (f:=fun s => loadAt n f q a r s + bucket n f q p s)
     (g:=fun _ => 1) (packed n f q a r p h)
  rw [mass_add,massEq,constant_mass,Nat.mul_one] at le
  exact le
theorem scale {n h k : Nat} {q v : Seen} (c : paid n q ≤ k) (l : k≤h) :
    power n * power (h-k) ≤ power h * mass n (box n q v) := by
  have eq : power (paid n q) * mass n (box n q v) = power n := volume_law n q v
  rw [←eq,Nat.mul_right_comm,show power (paid n q)*power (h-k) =
    power (paid n q+(h-k)) from (Nat.pow_add _ _ _).symm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (show 0<2 by decide) (show paid n q+(h-k)≤h by omega))

theorem coin (n h : Nat) (v q : Seen) :
    power n*(h+1) ≤ power n*paid n q + power h*mass n (box n q v) := by
  by_cases le : paid n q ≤ h
  · have growth (i : Nat) : i+1 ≤ power i := by
      unfold power
      induction i with
      | zero => decide
      | succ i ih => rw [Nat.pow_succ];omega
    have p := Nat.mul_le_mul_left (power n)
      (show h+1 ≤ paid n q + power (h-paid n q) by have := growth (h-paid n q);omega)
    rw [Nat.mul_add _ (paid n q)] at p
    exact Nat.le_trans p (Nat.add_le_add_left (scale (v:=v) (Nat.le_refl _) le) _)
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.lt_of_not_ge le)) (Nat.le_add_right _ _)

theorem budget (n r a h : Nat) (f q : Panel) :
    power n*((h+1)*r) ≤ power n*total n q a r + power h*extent n f q a r := by
  induction r with
  | zero => simp [total,extent]
  | succ r ih =>
    rw [Nat.mul_succ,Nat.mul_add _ ((h+1)*r),total,extent,Nat.mul_add _ (total n q a r),Nat.mul_add _ (extent n f q a r)]
    exact Nat.le_trans (Nat.add_le_add ih (coin n h (col f (a+r)) (col q (a+r))))
      (by unfold bucket cost;omega)

theorem use_bonus (n r a h p credit : Nat) (f q : Panel) (ok : Apart n f q a r p)
    (le : power n*credit ≤ power h*mass n (bucket n f q p)) :
    (h+1)*r + credit ≤ total n q a r + power h := by
  have cap : extent n f q a r + mass n (bucket n f q p) ≤ power n := packing_law n f q a r p ok
  have limit := Nat.mul_le_mul_left (power h) cap
  rw [Nat.mul_add,Nat.mul_comm (power h) (power n)] at limit
  have c := budget n r a h f q
  have pos : 0<power n := Nat.pow_pos (show 0<2 by decide)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add,Nat.mul_add (power n) (total n q a r)]
  omega

theorem charge_law : ChargeLaw := by
  intro n f q a r p h ok
  have e := use_bonus n r a h p 0 f q ok (by simp)
  rw [Nat.add_zero] at e; exact e

theorem bonus_law : BonusLaw := by
  intro n f q a r p h k ok costHere bound
  exact use_bonus n r a h p (power (h-k)) f q ok
    (scale (q:=col q p) (v:=col f p) (k:=k) costHere bound)
end Calls
