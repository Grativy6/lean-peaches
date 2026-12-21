import Travel

/- The retained fraction reverses order on the sloping part of the outlet.
   Work out which endpoint of each onset interval is the costly one. -/
noncomputable section
namespace Edges
open Travel Drain Leaky Tubes ExamplePrice

def top (up : Bool) : ℝ := if up then 1 + rate 1000 else 1 - rate 1000

def prior (m : Mode) (up : Bool) : Bool :=
  match m with
  | .slope => !up
  | _ => up

def edge (f : ℝ) : ℕ → Bool → ℝ
  | 0, _ => 0
  | n+1, up =>
    act (plan n) (top up) (speed * edge f n (prior (plan n) up) + f)

theorem encloses {t : ℕ → ℝ} (ht : permitted t) {f : ℝ} (hf : source f)
    (n : ℕ) (hn : n ≤ 17) :
    edge f n false ≤ states 25 f t n ∧ states 25 f t n ≤ edge f n true := by
  induction n with
  | zero => simp [edge,states,Bucket.trace]
  | succ n ih =>
    obtain ⟨l,u⟩ := ih (by omega)
    have s : 0 ≤ speed := Cross.valid_split.1
    have a := mul_le_mul_of_nonneg_left l s
    have b := mul_le_mul_of_nonneg_left u s
    obtain ⟨p,q⟩ := abs_le.mp (ht n)
    rw [level ht hn hf,edge,edge]
    cases plan n <;> simp only [prior,act,top,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith

theorem prefix_independent (t v : ℕ → ℝ) (f : ℝ) {n : ℕ} (h : ∀ i, i < n → t i = v i) :
    states 25 f t n = states 25 f v n := by
  induction n with
  | zero => simp [states,Bucket.trace]
  | succ n ih =>
    rw [Drain.next,Drain.next,input,input,h n (by omega),ih (fun i hi => h i (by omega))]

theorem attained {f : ℝ} (hf : source f) (n : ℕ) (hn : n ≤ 17) (up : Bool) :
    ∃ t, permitted t ∧ states 25 f t n = edge f n up := by
  induction n generalizing up with
  | zero => exact ⟨fun _ => 1,Back.no_wobble 1000,by simp [edge,states,Bucket.trace]⟩
  | succ n ih =>
    obtain ⟨v,hv,eq⟩ := ih (by omega) (prior (plan n) up)
    let t (i : ℕ) := if i = n then top up else v i
    have ht : permitted t := by
      intro i
      by_cases e : i = n
      · cases up <;> norm_num [t,e,top,rate,S,abs_le]
      · simpa only [t,ite_eq_right e] using hv i
    have same : states 25 f t n = states 25 f v n :=
      prefix_independent t v f (fun i hi => ite_eq_right (ne_of_lt hi))
    refine ⟨t,ht,?_⟩
    rw [level ht hn hf,same,eq,show t n = top up by simp [t],edge]

/-- These are the two closest allowed final levels. -/
def left := edge b 17 true
def right := edge a 17 false
def guaranteed (E mark : ℝ) : Prop :=
  ∀ t v, permitted t → permitted v →
    Meter.Meets noise E (states 25 b v 17) (states 25 a t 17) mark

theorem widen {E mark l₀ r₀ x y : ℝ} (ep : 0 ≤ E)
    (g : Meter.Meets noise E l₀ r₀ mark) (l : x ≤ l₀) (u : r₀ ≤ y) :
    Meter.Meets noise E x y mark := by
    exact ⟨l.trans_lt g.1,g.2.1.trans_le u,
      g.2.2.1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr g.1.le) (by linarith) 2) ep),
      g.2.2.2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr g.2.1.le) (by linarith) 2) ep)⟩

theorem worst_pair {E mark : ℝ} (ep : 0 ≤ E) :
    guaranteed E mark ↔ Meter.Meets noise E left right mark := by
  constructor
  · intro g
    obtain ⟨t,h₁,u⟩ := attained (f:=a) (Or.inl rfl) 17 le_rfl false
    obtain ⟨v,h₂,w⟩ := attained (f:=b) (Or.inr rfl) 17 le_rfl true
    have ok := g t v h₁ h₂
    rw [u,w] at ok
    exact ok
  · intro g t v ht hv
    have l : states 25 b v 17 ≤ left := (encloses hv (Or.inr rfl) 17 le_rfl).2
    have u : right ≤ states 25 a t 17 := (encloses ht (Or.inl rfl) 17 le_rfl).1
    exact widen ep g l u

def oldMark : ℝ := 0.41762375
def fixedBill := max (noise/(oldMark-left)^2) (noise/(right-oldMark)^2)
def bestBill := Meter.energy noise left right
def bestMark := (left+right)/2

theorem old_works : guaranteed 0.63 oldMark :=
  fun _ _ ht hv => (Back.back_17 ht hv).2.2.2

theorem spans : left < oldMark ∧ oldMark < right := by
  have h := (worst_pair (by norm_num : (0:ℝ) ≤ 0.63)).mp old_works
  exact ⟨h.1,h.2.1⟩

theorem fixed_iff {E : ℝ} (ep : 0 ≤ E) :
    guaranteed E oldMark ↔ fixedBill ≤ E :=
  (worst_pair ep).trans (Meter.fixed_mark spans.1 spans.2)

theorem best_iff {E : ℝ} (ep : 0 ≤ E) :
    (∃ m, guaranteed E m) ↔ bestBill ≤ E := by
  simp only [worst_pair ep]
  exact Meter.best_read (spans.1.trans spans.2) ep

theorem best_mark {E : ℝ} (ep : 0 ≤ E) (ok : bestBill ≤ E) :
    guaranteed E bestMark := by
  have h := (Meter.midpoint (spans.1.trans spans.2) ep).mp
    (by simpa only [worst_pair ep] using (best_iff ep).mpr ok)
  apply (worst_pair ep).mpr
  have e := spans.1.trans spans.2
  unfold bestMark
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end Edges
