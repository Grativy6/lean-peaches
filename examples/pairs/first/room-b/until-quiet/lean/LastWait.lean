import LastHit
open Window.Warning Window.FiniteHits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
set_option Elab.async false

namespace LastWait

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def someMap (f : (Nat → Nat) → Prop) := ∃ p, f p
def plusN (a b : Nat) := a+b
def minusN (a b : Nat) := a-b
def timesN (a b : Nat) := a*b
def bell := Extra
def quo (a b : Nat) := a / b
def remN (a b : Nat) := a % b
def smaller (a b : Nat) := min a b
def issue (n x a : Nat) := if x≤n then a+1 else 0

def LastAt : Nat → Nat → Prop :=
fun k n => both (bell n k) (allN (fun j => implies (bell j k) (leN j n)))

def After : Nat → Nat → Nat → Prop :=
fun k n w => someN (fun j => both (leN (plusN n w) j) (bell j k))

def RoundUp : Nat → Nat → Nat :=
fun d h => quo (minusN (plusN h d) 1) d

def Price : Nat → Nat → Nat → Nat :=
fun n d h => plusN 2 (smaller (quo n d) (RoundUp d h))

def Ticket : Nat → Nat → Nat → Nat → Nat :=
fun n d h x => issue n x (smaller (quo (minusN n x) d) (RoundUp d h))

def Answer : Nat → Nat → Nat → Nat → Nat → Prop :=
fun n d r a w => both (ltN 0 a)
  (leN w (plusN (timesN d (minusN a 1)) (remN (minusN (plusN n d) r) d)))

def Fits : Nat → Nat → Nat → Nat → (Nat → Nat) → Prop :=
fun k d h s g => both (allN (fun x => ltN (g x) s))
  (allN (fun x => allN (fun y => implies (eqN (remN x d) (remN y d))
    (implies (eqN (g x) (g y)) (allN (fun w => implies (leN w h)
       (iffP (After k x w) (After k y w))))))))

def Enough : Nat → Nat → Nat → Nat → Prop :=
fun k d h s => someMap (fun g => Fits k d h s g)

def LastLaw : Prop :=
allN (fun k => iffP (someN (fun n => LastAt k n)) (leN 2 k))

def EndsLaw : Prop :=
both (LastAt 2 90) (LastAt 3 23)

def ReadyLaw : Prop :=
allN (fun k => allN (fun n => implies (LastAt k n)
  (allN (fun x => allN (fun w => iffP (After k x w) (leN (plusN x w) n))))))

def PriceLaw : Prop :=
allN (fun k => allN (fun n => allN (fun d => allN (fun h => allN (fun s =>
  implies (LastAt k n) (implies (ltN 0 d)
    (iffP (Enough k d h s) (leN (Price n d h) s))))))))

def TicketLaw : Prop :=
allN (fun k => allN (fun n => allN (fun d => allN (fun h =>
  implies (LastAt k n) (implies (ltN 0 d)
    (both (Fits k d h (Price n d h) (Ticket n d h))
      (allN (fun x => allN (fun w => implies (leN w h)
         (iffP (Answer n d (remN x d) (Ticket n d h x) w) (After k x w)))))))))))

def FullLaw : Prop :=
allN (fun n => allN (fun d => allN (fun h => implies (ltN 0 d)
  (iffP (eqN (Price n d h) (plusN 2 (quo n d)))
     (either (eqN (quo n d) 0) (ltN (timesN (minusN (quo n d) 1) d) h))))))

def EndlessLaw : Prop :=
allN (fun k => allN (fun d => allN (fun h => allN (fun s =>
  implies (leN k 1) (iffP (Enough k d h s) (ltN 0 s))))))

theorem last_law : LastLaw := by
  exact Window.FiniteHits.last_iff

theorem ends_law : EndsLaw := by
  constructor
  · refine ⟨(Window.Warning.two_iff 90).mpr (.inr rfl),?_⟩
    intro i H
    have e := (Window.Warning.two_iff i).mp H
    unfold leN
    omega
  · refine ⟨(Window.Warning.three_iff 23).mpr (.inr rfl),?_⟩
    intro i H
    have e := (Window.Warning.three_iff i).mp H
    unfold leN
    omega

theorem ready_law : ReadyLaw := by
  intro k n L x w
  constructor
  · rintro ⟨j,A,B⟩
    exact Nat.le_trans A (L.2 j B)
  · intro H
    exact ⟨n,H,L.1⟩

private theorem deadline {k n : ℕ} (L : LastAt k n) (x w : ℕ) :
    After k x w ↔ x+w ≤ n := ready_law k n L x w

private theorem room (n d h x : ℕ) : Ticket n d h x < Price n d h := by
  have A : (n-x)/d ≤ n/d := Nat.div_le_div_right (Nat.sub_le _ _)
  unfold Ticket Price issue smaller plusN minusN quo
  split
  · have V := min_le_min_right (RoundUp d h) A
    exact Nat.lt_of_le_of_lt (Nat.succ_le_succ V) (by
      rw [Nat.add_comm 2]
      exact Nat.lt_succ_self _)
  · exact Nat.lt_of_lt_of_le (by decide : 0<2) (Nat.le_add_right _ _)

private theorem ceiling_upper {d : ℕ} (P : 0 < d) (h : ℕ) : h ≤ d*RoundUp d h := by
  have r := Nat.mod_lt (h+d-1) P
  have v := Nat.div_add_mod (h+d-1) d
  unfold RoundUp quo minusN plusN
  omega

private theorem ceiling_lower {d h i : ℕ} (P : 0 < d) (L : i < RoundUp d h) : i*d < h := by
  have e := (Nat.lt_div_iff_mul_lt P).mp (show i < (h+d-1)/d from L)
  omega

private theorem decode {k n d h : ℕ} (L : LastAt k n) (P : 0<d) (x w : ℕ) (W : w≤h) :
    Answer n d (x%d) (Ticket n d h x) w ↔ After k x w := by
  rw [deadline L]
  unfold Answer Ticket issue both plusN ltN leN minusN remN smaller timesN quo
  split
  · rename_i X
    have E : (n+d-x%d)%d=(n-x)%d := by
      have div := Nat.div_add_mod x d
      rw [show n+d-x%d=n-x+(x/d+1)*d by rw [Nat.add_mul,one_mul,Nat.mul_comm (x/d) d];omega,
        Nat.add_mul_mod_self_right]
    rw [E]
    rcases le_total ((n-x)/d) (RoundUp d h) with V|V
    · rw [min_eq_left V,Nat.add_sub_cancel,Nat.div_add_mod, and_iff_right (Nat.succ_pos _)]
      omega
    · rw [min_eq_right V,Nat.add_sub_cancel]
      have cap := ceiling_upper P h
      have bound := Nat.mul_le_mul_left d V
      have e := Nat.div_add_mod (n-x) d
      omega
  · omega

private theorem send {k n d h s : ℕ} (L : LastAt k n) (P : 0<d) (C : Price n d h ≤ s) :
    Fits k d h s (Ticket n d h) := by
  refine ⟨fun x => Nat.lt_of_lt_of_le (room n d h x) C,?_⟩
  intro x y X Y w W
  change x%d = y%d at X
  change Ticket n d h x = Ticket n d h y at Y
  change After k x w ↔ After k y w
  rw [← decode L P x w (show w≤h from W), ← decode L P y w (show w≤h from W), X,Y]

-- One start after the last hit, followed by starts stepping back a
-- complete period at a time. They all have the same public phase.
private def mark (n d : ℕ) : ℕ → ℕ
  | 0 => n+d
  | i+1 => n-i*d

private theorem location {n d h i : ℕ} (P : 0 < d)
    (L : i+1 < Price n d h) : i*d ≤ n ∧ i ≤ RoundUp d h := by
  change i+1 < 2+min (n/d) (RoundUp d h) at L
  have A : i ≤ min (n/d) (RoundUp d h) := by omega
  exact ⟨(Nat.le_div_iff_mul_le P).mp (le_min_iff.mp A).1,(le_min_iff.mp A).2⟩

private theorem phase {n d h i : ℕ} (P : 0 < d)
    (L : i < Price n d h) : mark n d i % d=n%d := by
  cases i with
  | zero => rw [mark,Nat.add_mod_right]
  | succ i =>
    rw [mark]
    have E := Nat.add_mul_mod_self_right (n-i*d) i d
    rw [Nat.sub_add_cancel (location P L).1] at E
    exact E.symm

private theorem separate {k n d h s i j : ℕ} {g : ℕ → ℕ}
    (L : LastAt k n) (P : 0<d) (G : Fits k d h s g)
    (I : i < j) (J : j < Price n d h) : g (mark n d i) ≠ g (mark n d j) := by
  intro Y
  have X := (phase P (I.trans J)).trans (phase P J).symm
  have E : ∀ w, w≤h → (After k (mark n d i) w ↔ After k (mark n d j) w) :=
    G.2 _ _ X Y
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨left,right⟩ := location P J
    cases i with
    | zero =>
      have T := E 0 (Nat.zero_le _)
      rw [deadline L,deadline L,mark,mark] at T
      omega
    | succ i =>
      have lt : i<j := Nat.lt_of_succ_lt_succ I
      have W := ceiling_lower P (lt.trans_le right)
      have A := Nat.mul_lt_mul_of_pos_right lt P
      have T := E (i*d+1) W
      rw [deadline L,deadline L,mark,mark] at T
      omega

theorem price_law : PriceLaw := by
  intro k n d h s L P
  constructor
  · rintro ⟨g,G⟩
    let f : Fin (Price n d h) → Fin s := fun i => ⟨g (mark n d i.val),G.1 _⟩
    have inj : Function.Injective f := by
      intro i j eq
      have e : g (mark n d i.val)=g (mark n d j.val) := congrArg Fin.val eq
      rcases lt_trichotomy i.val j.val with a|a|a
      · exact (separate L P G a j.isLt e).elim
      · exact Fin.ext a
      · exact (separate L P G a i.isLt e.symm).elim
    simpa only [leN,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  · intro L0
    exact ⟨Ticket n d h,send L P L0⟩

theorem ticket_law : TicketLaw := by
  intro k n d h L P
  exact ⟨send L P le_rfl,fun x w W => decode L P x w W⟩

theorem full_law : FullLaw := by
  intro n d h D
  change 0 < d at D
  change 2+min (n/d) (RoundUp d h)=2+n/d ↔ (n/d=0 ∨ (n/d-1)*d<h)
  by_cases z : n/d=0
  · rw [z]
    simp
  have step : (n/d-1)*d < h ↔ n/d-1 < RoundUp d h := by
    unfold RoundUp quo minusN plusN
    rw [Nat.lt_div_iff_mul_lt D]
    have A : h+d-1-(d-1)=h := by omega
    rw [A]
  rw [step]
  have positive : 0 < n/d := Nat.pos_of_ne_zero z
  omega

theorem endless_law : EndlessLaw := by
  intro k d h s K
  constructor
  · rintro ⟨g,G⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (G.1 0)
  · intro S
    have A : ∀ x w, After k x w := fun x w => (Window.FiniteHits.endless_iff k).mpr K (x+w)
    exact ⟨fun _ => 0,fun _ => S,fun x y _ _ w _ => iff_of_true (A x w) (A y w)⟩

end LastWait
