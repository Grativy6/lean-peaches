import Blueprint
import Clocks

namespace Window.Delay
open Window.Narrow Window.Warning

def reject (k n : ℕ) (clocks : List Clock) : Bool :=
  clocks.any fun a => clocks.any fun b => disagrees k n a b

def Checked (k : ℕ) (clocks : List Clock) : Prop := ∀ a∈clocks, Valid k a
instance (k : ℕ) (clocks : List Clock) : Decidable (Checked k clocks) := by
  unfold Checked;infer_instance

theorem safe {k n : ℕ} (hk : 0<k) (large : 2*k+1<n) {cs : List Clock}
    (valid : Checked k cs) (ex : Extra n k) : reject k n cs=false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨a,m,t⟩ := List.any_eq_true.mp bad
  obtain ⟨b,l,d⟩ := List.any_eq_true.mp t
  exact impossible hk large (valid a m) (valid b l) d ex

def span (k : ℕ) := 2*k-1
def shortlist (k : ℕ) :=
  (plan k (span k)).filter (fun n => Window.Block.stop (k/2)%(n+1)==0)

def ask (k : ℕ) (cs : List Clock) := (shortlist k).filter fun n => !reject k n cs

def readFlags (k : ℕ) (cs : List Clock) (f : ℕ → Bool) :=
  (2*k+1) :: (ask k cs).filter f

def powerFlag (k n : ℕ) := (sample k n).2

def winners (k : ℕ) (cs : List Clock) := readFlags k cs (powerFlag k)

theorem preserved {k n : ℕ} (lo : 3≤k) (odd : Odd k) {cs : List Clock}
    (valid : Checked k cs) (large : 2*k+1<n) (hit : Extra n k) : n∈ask k cs := by
  have hk : 0<k := by omega
  have a := covers hk hit large (Window.Block.band_bits n k lo odd hit)
  have d : n+1 ∣ Window.Block.stop (k/2) := by
    obtain ⟨m,rfl⟩ := odd
    rw [show (2*m+1)/2=m by omega]
    exact Window.Block.tighter_divisor _ _ (by omega) hit
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨a,beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd d)⟩,
    by rw [safe hk large valid hit];rfl⟩

theorem ask_range {k n : ℕ} (hk : 0<k) {cs : List Clock} (h : n∈ask k cs) :
    2*k+1<n ∧ n<2^(2*k-1) :=
  plan_range hk (List.mem_filter.mp (List.mem_filter.mp h).1).1

theorem exact_flags {k : ℕ} (lo : 3≤k) (odd : Odd k) {cs : List Clock}
    (valid : Checked k cs) (n : ℕ) : n∈winners k cs ↔ Extra n k := by
  rw [winners,readFlags,List.mem_cons,List.mem_filter,powerFlag,sample_exact]
  constructor
  · rintro (rfl|⟨m,p⟩)
    · exact halfway _
    have := (ask_range (by omega) m).1
    exact (power_iff _ _).mpr ⟨by omega,p⟩
  · intro h
    rcases (lower_half n k h).eq_or_lt with e|l
    · exact .inl e.symm
    · exact .inr ⟨preserved lo odd valid l h,((power_iff _ _).mp h).2⟩

theorem ask_price {k : ℕ} (hk : 0<k) (cs : List Clock) :
    (ask k cs).length ≤ k*(2*k-2-k.log2) := by
  apply (List.length_filter_le _ _).trans
  apply (List.length_filter_le _ _).trans
  rw [show 2*k-2-k.log2=span k-(k.log2+1) by unfold span;omega]
  exact total hk _

theorem ordered {k : ℕ} (hk : 0<k) (cs : List Clock) : (ask k cs).Pairwise (·<·) :=
  ((order hk (span k)).filter _).filter _

theorem reader_ordered {k : ℕ} (hk : 0<k) (cs : List Clock) (f : ℕ → Bool) :
    (readFlags k cs f).Pairwise (·<·) := by
  rw [readFlags,List.pairwise_cons]
  exact ⟨fun _ h => (ask_range hk (List.mem_filter.mp h).1).1,(ordered hk cs).filter _⟩

-- For this specific reader every queried flag is live.
theorem inspect_iff {k : ℕ} (hk : 0<k) (cs : List Clock) (f g : ℕ → Bool) :
    readFlags k cs f=readFlags k cs g ↔ ∀ n∈ask k cs, f n=g n := by
  constructor
  · intro eq n m
    have ne := (ask_range hk m).1.ne'
    have e := congrArg (fun l => n∈l) eq
    simp only [readFlags,List.mem_cons,ne,false_or,List.mem_filter,m,true_and] at e
    exact Bool.eq_iff_iff.mpr (Iff.of_eq e)
  · intro h
    rw [readFlags,readFlags,List.filter_congr h]

theorem all_with_flags {k : ℕ} (lo : 3≤k) (odd : Odd k) {cs : List Clock}
    (valid : Checked k cs) (f : ℕ → Bool) (agree : ∀ n∈ask k cs, f n=powerFlag k n)
    (n : ℕ) : n∈readFlags k cs f ↔ Extra n k := by
  rw [(inspect_iff (by omega : 0<k) cs f _).mpr agree]
  exact exact_flags lo odd valid n

end Window.Delay
