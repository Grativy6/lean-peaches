import AlignedAxis

/-! A sharp bound when the second check comes at a neighboring, known
time. The observed reference values are evaluated at the actual times.
The last theorem treats a late check compared with the scheduled value. -/
noncomputable section
namespace RingLab.Axis
open Real RingLab.Mixture

def refWidth (s : ℝ) := 2+2*s
def testWidth (s c : ℝ) := 2*(c-s)
def kernel (s c : ℝ) : Flow := fun t => ω 1 (width (2*c-4*s) (1/2) t)
def factor (s c : ℝ) := 8*(testWidth s c)^2/(refWidth s + testWidth s c)^2
def distBill (s : ℝ) (F G : Flow) := energyAt (F + (-1:ℝ) • G) s

variable {s c : ℝ}

theorem kr (hc : 2*s<c) : Realized (kernel s c) := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 2*c-4*s,fun _ => by linarith,?_⟩
  funext t q; simp [g,kernel]

private theorem widths (hs : 0 ≤ s) (hc : 2*s<c) :
    0 < refWidth s ∧ 0 < testWidth s c := by
  unfold refWidth testWidth
  constructor <;> linarith

theorem kernel_dot (hs : 0 ≤ s) (hc : 2*s<c) (F : World) :
    dot F.val (kernel s c) s = π/2 * spin c F := by
  rw [axial]
  obtain ⟨F,ι,fi,w,a,ha,rfl⟩ := F
  have node : kernel s c s = g (fun _ : Unit => 1) (fun _ => 2*c-4*s) (1/2) s := by
    funext q; simp [kernel,g]
  rw [dot]
  change pairing (g w a (1/2) s) (kernel s c s) = π/2 * (g w a (1/2) c 0)
  rw [node,energy_pair _ _ _ _ _ _ (fun i => positive (ha i) (by norm_num) hs)
    (fun _ => positive (by linarith) (by norm_num) hs)]
  simp only [Fintype.sum_unique]
  rw [g,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show width (a i) (1/2) s + width (2*c-4*s) (1/2) s =
    width (a i) (1/2) c by unfold width; ring, ω]
  simp
  ring

theorem standard_bill (hs : 0 ≤ s) : energyAt classic s = π/(8*(refWidth s)^2) := by
  have u : 0 < refWidth s := by unfold refWidth; positivity
  have e : classic s = ω 1 (refWidth s) := by unfold classic refWidth width; congr 1;ring
  rw [energyAt,dot,e,(cross _ _ u u).2]
  ring

theorem kernel_bill (hs : 0 ≤ s) (hc : 2*s<c) :
    energyAt (kernel s c) s = π/(8*(testWidth s c)^2) := by
  have w := (widths hs hc).2
  have e : kernel s c s = ω 1 (testWidth s c) := by
    unfold kernel width testWidth;congr 1;ring
  rw [energyAt,dot,e,(cross _ _ w w).2]
  ring

theorem standard_spin (s c : ℝ) :
    spin c original = 1/(refWidth s + testWidth s c)^2 := by
  rw [axial]
  change ω 1 (width 2 (1/2) c) 0 = _
  rw [show width 2 (1/2) c = refWidth s + testWidth s c by
    unfold width refWidth testWidth;ring]
  simp [ω]

theorem paired (hs : 0 ≤ s) (hc : 2*s<c) :
    factor s c * energyAt (kernel s c) s = 2*dot classic (kernel s c) s := by
  have k := kernel_dot hs hc original
  change dot classic (kernel s c) s = _ at k
  have w := widths hs hc
  obtain ⟨a,b⟩ := w
  rw [kernel_bill hs hc,k,standard_spin s c,factor]
  field_simp

def reflected (_hs : 0 ≤ s) (hc : 2*s<c) : World :=
  ⟨(-1:ℝ) • classic + factor s c • kernel s c,
    plus (times _ realized_classic) (times _ (kr hc))⟩

theorem same_pair (hs : 0 ≤ s) (hc : 2*s<c) :
    total s (reflected hs hc) = total s original ∧
    spin c (reflected hs hc) = spin c original := by
  have k := kr hc
  have eq := paired hs hc
  have base : energyAt ((-1:ℝ) • classic) s = energyAt classic s := by
    rw [energyAt,right_scale,comm,right_scale,energyAt];ring
  have n : dot ((-1:ℝ) • classic) (kernel s c) s = -dot classic (kernel s c) s := by
    rw [comm, right_scale,comm];ring
  constructor
  · change energyAt ((-1:ℝ) • classic + factor s c • kernel s c) s = energyAt classic s
    rw [expand hs (times (-1) realized_classic) k,base,n]
    linear_combination factor s c * eq
  apply mul_left_cancel₀ (by positivity : π/2 ≠ 0)
  rw [←kernel_dot hs hc,←kernel_dot hs hc]
  change dot ((-1:ℝ) • classic + factor s c • kernel s c) (kernel s c) s =
    dot classic (kernel s c) s
  rw [comm,affine hs k (times _ realized_classic) k,comm _ ((-1:ℝ) • classic),n]
  change -_ + factor s c * energyAt (kernel s c) s = _
  linarith

theorem sum_identity (hs : 0 ≤ s) (hc : 2*s<c) (F : World) :
    distBill s F.val classic + distBill s F.val (reflected hs hc).val =
      2*(total s F + total s original) - factor s c * π * spin c F := by
  have p := paired hs hc
  have k := kr hc
  have e : F.val + (-1:ℝ) • (reflected hs hc).val =
      F.val + (1:ℝ) • classic + (-(factor s c)) • kernel s c := by
    change F.val + (-1:ℝ) • ((-1:ℝ) • classic + factor s c • kernel s c) = _
    rw [smul_add,smul_smul,smul_smul];simp [add_assoc]
  have mixed : dot (F.val + (1:ℝ) • classic) (kernel s c) s =
      π/2*spin c F + 1*dot classic (kernel s c) s := by
    rw [comm,affine hs k F.property realized_classic,comm _ F.val,comm _ classic,kernel_dot hs hc]
  rw [distBill,distBill,e,expand hs F.property realized_classic,
      expand hs (plus F.property (times 1 realized_classic)) k,mixed,
      expand hs F.property realized_classic]
  change _ = 2*(energyAt F.val s + energyAt classic s) - _
  linear_combination factor s c * p

def limit (s c : ℝ) :=
  4*total s original - factor s c * π * spin c original

theorem upper (hs : 0 ≤ s) (hc : 2*s<c) (F : World)
    (bill : total s F = total s original) (read : spin c F = spin c original) :
    distBill s F.val classic ≤ limit s c := by
  have e := sum_identity hs hc F
  rw [bill,read] at e
  have d : 0 ≤ distBill s F.val (reflected hs hc).val := nonnegative _ _
  unfold limit
  linarith

theorem attain (hs : 0 ≤ s) (hc : 2*s<c) :
    distBill s (reflected hs hc).val classic = limit s c := by
  let G := reflected hs hc
  have z : distBill s G.val G.val = 0 := by
    simp [distBill,energyAt,dot,pairing]
  have e := sum_identity hs hc (reflected hs hc)
  rw [z, (same_pair hs hc).1, (same_pair hs hc).2] at e
  unfold limit
  linarith

def shift (s c : ℝ) := (matchTime s - c) / (1+c)

theorem exact_limit (hs : 0 ≤ s) (hc : 2*s<c) :
    limit s c = 4*total s original * (shift s c)^2 * (2-(shift s c)^2) := by
  have w := widths hs hc
  obtain ⟨a,b⟩ := w
  have f : shift s c = (refWidth s-testWidth s c)/(refWidth s+testWidth s c) := by
    have p : 0 < 1+c := by linarith
    unfold shift
    rw [div_eq_div_iff p.ne' (add_pos a b).ne']
    unfold matchTime refWidth testWidth
    ring
  have e : total s original = π/(8*(refWidth s)^2) := standard_bill hs
  rw [limit,e,factor,standard_spin s c,f]
  field_simp
  ring

theorem late_too_small (hs : 0 ≤ s) (late : matchTime s < c) (F : World)
    (bill : total s F = total s original) : spin c F < spin (matchTime s) original := by
  unfold matchTime at late
  have hc : 2*s<c := by linarith
  obtain ⟨a,b⟩ := widths hs hc
  have high : refWidth s < testWidth s c := by unfold refWidth testWidth; linarith
  let z := testWidth s c / refWidth s
  have j : 1 < z := (one_lt_div a).mpr high
  have ka : z^2*energyAt (kernel s c) s = energyAt classic s := by
    rw [kernel_bill hs hc,standard_bill hs]
    unfold z;field_simp
  have z0 := nonnegative (F.val + (-z) • kernel s c) s
  rw [expand hs F.property (kr hc),neg_sq,ka,kernel_dot hs hc] at z0
  change energyAt F.val s = energyAt classic s at bill
  rw [bill,standard_bill hs] at z0
  rw [standard_spin s (matchTime s),
    show testWidth s (matchTime s)=refWidth s by unfold matchTime refWidth testWidth;ring]
  by_contra! h
  have h' : 1/(refWidth s+refWidth s)^2 < z * spin c F :=
    lt_of_le_of_lt h (lt_mul_of_one_lt_left (by exact lt_of_lt_of_le (by positivity) h) j)
  have u := mul_lt_mul_of_pos_left h' pi_pos
  rw [show π * (1/(refWidth s+refWidth s)^2) = 2*(π/(8*refWidth s^2)) by field_simp; ring] at u
  linarith

#print axioms same_pair
#print axioms sum_identity
#print axioms upper
#print axioms attain
#print axioms exact_limit
#print axioms late_too_small
end RingLab.Axis
