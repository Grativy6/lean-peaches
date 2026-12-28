import Refund

namespace TwoSlips

def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def deny (p : Prop) := ¬ p
def implies (a b : Prop) := a → b
def iffP (a b : Prop) := a ↔ b
def allN (p : Nat → Prop) := ∀ i, p i
def allB (p : Bool → Prop) := ∀ b, p b
def someN (p : Nat → Prop) := ∃ i, p i
def someB (p : Bool → Prop) := ∃ b, p b
def eqN (i j : Nat) := i = j
def leN (i j : Nat) := i ≤ j
def ltN (i j : Nat) := i < j
def eqB (a b : Bool) := a = b
def porch := false
def dust := true
def yes := true
def choose (b : Bool) (i j : Nat) := if b then i else j
def test (b : Bool) (p q : Prop) := if b then p else q
def same (i j : Nat) := decide (i = j)
def plus (i j : Nat) := i+j
def times (i j : Nat) := i*j
def sub (i j : Nat) := i-j
def qr (n d : Nat) := ReviewerTwo.slip n d
def refunded (n d : Nat) := qr n d = (0,n)
def identical (n d e : Nat) := qr n d = qr n e

def vec (a b c d e f g h i j : Nat) : Nat → Nat :=
  fun k => [a,b,c,d,e,f,g,h,i,j][k]?.getD 0
def sumTen (f : Nat → Nat) := ((List.range 10).map f).sum

def RefundLaw : Prop :=
allN (fun n => allN (fun d =>
  iffP (refunded n d) (either (eqN d 0) (ltN n d))))

def SameLaw : Prop :=
allN (fun n => allN (fun d => allN (fun e =>
  iffP (identical n d e) (either (eqN d e) (both (refunded n d) (refunded n e))))))

def IsolateLaw : Prop :=
allN (fun n => allN (fun k =>
  iffP (allN (fun d => implies (refunded n d) (iffP (leN d k) (eqN d 0))))
       (leN k n)))

def TailLaw : Prop :=
allN (fun n => allN (fun limit =>
  someN (fun d => someN (fun e =>
    both (ltN d e) (both (refunded n d) (both (refunded n e)
      (allN (fun k => implies (leN k limit) (both (ltN k d) (ltN k e))))))))))

def Slot : Nat → Nat → Nat → Nat → Nat → Nat :=
fun d j a i v => choose (same j i) a (times v d)

def Rows : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun b ab ac ad bc bd cd p q =>
  both (eqN (plus (plus ab cd) p) (plus (plus ac ad) (plus bc bd)))
    (test b
      (eqN (plus (plus (times 7 ab) (times 15 cd)) q)
           (plus (plus (times 3 ac) (times 5 ad)) (plus (times 21 bc) (times 35 bd))))
      (eqN (plus (plus (times 2 ab) ad) (plus (times 2 bd) q))
           (plus (times 4 ac) (plus (times 8 bc) (times 4 cd)))))

def Packet : Bool → Nat → Nat → Nat → Prop :=
fun b d j a =>
  Rows b (Slot d j a 0 22) (Slot d j a 1 64) (Slot d j a 2 17) (Slot d j a 3 54)
         (Slot d j a 4 7) (Slot d j a 5 47) (Slot d j a 6 71) (Slot d j a 7 797)

def RepairLaw : Prop :=
allB (fun b => allN (fun d => allN (fun j => allN (fun a =>
  implies (ltN 0 d)
    (iffP (Packet b d j a)
      (either (both (eqB b porch) (both (eqN j 0) (eqN a (times 24 d))))
              (both (eqB b dust) (both (eqN j 6) (eqN a (times 73 d))))))))))

def Agrees : Nat → Prop :=
fun k => someB (fun r => allB (fun b => allN (fun d => allN (fun j => allN (fun a =>
  implies (ltN 0 d) (implies (Packet b d j a)
    (iffP (eqB r yes) (leN (Slot d j a 0 22) (times k d)))))))))

def CutoffLaw : Prop :=
allN (fun k => iffP (Agrees k) (either (ltN k 22) (leN 24 k)))

def DeskLaw : Prop :=
both (deny (Agrees 23)) (Agrees 24)

def Apoint : Nat → Nat :=
vec 4 1 0 0 0 0 0 0 0 0

def Bpoint : Bool → Nat → Nat :=
fun b => vec 0 (choose b 1 0) 2 1 1 (choose b 0 1) 0 0 0 0

def Cpoint : Nat → Nat :=
vec 0 0 0 0 0 0 6 3 1 1

def Dpoint : Nat → Nat :=
vec 0 0 0 0 0 0 0 0 0 0

def Squared : (Nat → Nat) → (Nat → Nat) → Nat :=
fun u v => sumTen (fun i =>
  plus (times (sub (u i) (v i)) (sub (u i) (v i)))
       (times (sub (v i) (u i)) (sub (v i) (u i))))

def GeometryLaw : Prop :=
allB (fun b =>
  both (eqN (Squared Apoint (Bpoint b)) (choose b 22 24))
  (both (eqN (Squared Apoint Cpoint) 64)
  (both (eqN (Squared Apoint Dpoint) 17)
  (both (eqN (Squared (Bpoint b) Cpoint) 54)
  (both (eqN (Squared (Bpoint b) Dpoint) 7)
  (both (eqN (Squared Cpoint Dpoint) 47)
  (both (eqN (Squared (fun i => plus (Apoint i) (Bpoint b i)) Cpoint) (choose b 73 71))
        (eqN (Squared (fun i => plus (Apoint i) (times (choose b 7 2) (Bpoint b i)))
                      (fun i => times (choose b 3 4) (Cpoint i))) 797))))))))

theorem refund_law : RefundLaw := by
  intro n d
  exact ReviewerTwo.all_matching_divisors n d

theorem same_law : SameLaw := by
  intro n d e
  constructor
  · intro equal
    change (n/d, n%d) = (n/e, n%e) at equal
    have q : n/d = n/e := congrArg Prod.fst equal
    have r : n%d = n%e := congrArg Prod.snd equal
    by_cases h : n/d = 0
    · right
      have rem := ReviewerTwo.reconstruct n d
      rw [h, Nat.mul_zero, Nat.add_zero] at rem
      exact ⟨Prod.ext h rem, Prod.ext (q.symm.trans h) (r.symm.trans rem)⟩
    · left
      have left := ReviewerTwo.reconstruct n d
      have right := ReviewerTwo.reconstruct n e
      rw [← q, ← r] at right
      exact Nat.mul_right_cancel (Nat.pos_of_ne_zero h)
        (Nat.add_left_cancel (left.trans right.symm))
  · rintro (a|⟨a,b⟩)
    · unfold eqN at a; subst e; rfl
    · exact Eq.trans a (Eq.symm b)

theorem isolate_law : IsolateLaw := by
  intro n k
  constructor
  · intro h
    by_cases high : n < k
    · have bad : k = 0 := (h k ((refund_law n k).mpr (Or.inr high))).mp (Nat.le_refl _)
      omega
    · exact Nat.le_of_not_gt high
  · intro limit d slip
    rcases (refund_law _ _).mp slip with z | big
    · unfold eqN at z
      subst d
      exact ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩
    · unfold ltN at big
      unfold leN at limit
      unfold iffP leN eqN
      omega

theorem tail_law : TailLaw := by
  intro n limit
  refine ⟨n+limit+1, n+limit+2, Nat.lt_succ_self _,
    (refund_law _ _).mpr (Or.inr ?_), (refund_law _ _).mpr (Or.inr ?_), ?_⟩
  · unfold ltN; omega
  · unfold ltN; omega
  · intro k h
    unfold leN at h
    unfold both ltN
    omega

theorem repair_law : RepairLaw := by
  intro b d j a h
  unfold ltN at h
  have cases' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ 8≤j := by omega
  rcases cases' with e|e|e|e|e|e|e|e|e
  all_goals try subst j
  all_goals cases b <;>
    simp [Packet, Rows, Slot, iffP, either, both, eqB, eqN, porch, dust,
      test, same, choose, times, plus]
  all_goals repeat' first | omega | split

theorem reading {b : Bool} {d i a : Nat} (h : 0 < d) (match' : Packet b d i a) :
    Slot d i a 0 22 = choose b 22 24 * d := by
  rcases (repair_law b d i a h).mp match' with ⟨hb,hi,ha⟩|⟨hb,hi,ha⟩ <;>
    unfold eqB at hb <;> unfold eqN at hi ha <;> subst b i a <;> rfl

theorem cutoff_law : CutoffLaw := by
  intro k
  constructor
  · rintro ⟨r,h⟩
    have p := h porch 1 0 24 (by decide : 0 < 1)
      ((repair_law _ _ _ _ (by decide : 0 < 1)).mpr (.inl ⟨rfl,rfl,rfl⟩))
    have q := h dust 1 6 73 (by decide : 0 < 1)
      ((repair_law _ _ _ _ (by decide : 0 < 1)).mpr (.inr ⟨rfl,rfl,rfl⟩))
    have agree : 24 ≤ k ↔ 22 ≤ k := by
      simpa [iffP, leN, Slot, choose, same, times] using (Iff.trans (Iff.symm p) q)
    unfold either ltN leN
    omega
  · intro h
    refine ⟨decide (24 ≤ k), ?_⟩
    intro b d i a hd m
    change decide (24 ≤ k) = true ↔ Slot d i a 0 22 ≤ k * d
    rw [reading hd m, Nat.mul_le_mul_right_iff hd, decide_eq_true_eq]
    unfold either ltN leN at h
    cases b <;> simp [choose] <;> omega

theorem desk_law : DeskLaw := by
  exact ⟨fun h => (by decide : ¬(23 < 22 ∨ 24 ≤ 23)) ((cutoff_law _).mp h),
    (cutoff_law _).mpr (Or.inr (Nat.le_refl _))⟩

theorem geometry_law : GeometryLaw := by
  intro b
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TwoSlips
