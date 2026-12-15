import TurnGraph

/-! A pressure at s and a turn delayed until [s+x,s+y]. The kernel
is itself realizable in the original mixture family for s < x < y. -/
noncomputable section
namespace RingLab.Delayed
open Real Set MeasureTheory Finset RingLab.Mixture RingLab.Gauge

def masses (x y : ℝ) : Fin 2 → ℝ := ![4*y^2,-4*x^2]
def starts (s x y : ℝ) : Fin 2 → ℝ := ![2*(y-s),2*(x-s)]
def kernel (s x y : ℝ) := g (masses x y) (starts s x y) (1/2)
def price (x y : ℝ) := (y-x)^2/(2*(x+y))
def angle (s x y : ℝ) (F : Flow) := turn F (s+x) (s+y)

variable {x y s k : ℝ} {F : Flow}

theorem legal (hx : s < x) (hy : x < y) (i : Fin 2) : 0 < starts s x y i := by
  fin_cases i <;> simp [starts] <;> linarith

theorem real_kernel (hx : s < x) (hy : x < y) : Realized (kernel s x y) :=
  ⟨Fin 2, inferInstance, masses x y, starts s x y, legal hx hy, rfl⟩

theorem cross (hs : 0≤s) (hx : s<x) (hy : x<y) (valid : Realized F) :
    innerP (kernel s x y) F s = angle s x y F := by
  have xp := hs.trans_lt hx
  have yp := xp.trans hy
  have ha : 0 ≤ s+x := by linarith
  have hb : 0 ≤ s+y := by linarith
  obtain ⟨ι,fi,C,A,hA,rfl⟩ := valid
  rw [kernel,(pairings _ _ _ _ hs (legal hx hy) hA).2,angle,turn]
  unfold g
  rw [intervalIntegral.integral_finsetSum (s:=univ) (fun i _ => rate (hA i) ha hb (C i))]
  rw [Fin.sum_univ_two,←sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  rw [one_turn (hA i) ha hb]
  have hp := hA i
  norm_num [masses,starts,width]
  ring_nf
  field_simp
  ring

theorem norm_kernel (hs : 0≤s) (hx : s<x) (hy : x<y) :
    well (kernel s x y) s = price x y := by
  have xp := hs.trans_lt hx
  have yp := xp.trans hy
  have ha : 0 ≤ s+x := by linarith
  have hb : 0 ≤ s+y := by linarith
  rw [well,cross hs hx hy (real_kernel hx hy),angle,turn,kernel]
  unfold g
  rw [intervalIntegral.integral_finsetSum (s:=univ) (fun i _ =>
    rate (legal hx hy i) ha hb (masses x y i))]
  simp_rw [one_turn (legal hx hy _) ha hb]
  norm_num [Fin.sum_univ_succ,masses,starts,price]
  ring_nf
  field_simp
  ring

theorem square (hs : 0≤s) (hx : s<x) (hy : x<y) (valid : Realized F) (z : ℝ) :
    well (F+(-z) • kernel s x y) s =
      well F s - 2*z*angle s x y F + z^2*price x y := by
  have symm : innerP F (kernel s x y) s = innerP (kernel s x y) F s := by
    unfold innerP
    simp_rw [mul_comm (F s _)]
  rw [quadratic hs valid (real_kernel hx hy),symm,cross hs hx hy valid,norm_kernel hs hx hy]
  ring

theorem shifted (hs : 0≤s) (valid : Realized F) :
    Realized (fun t => F (t+s)) := by
  obtain ⟨ι,fi,C,A,hA,rfl⟩ := valid
  refine ⟨ι,fi,C,(fun i => A i+2*s),fun i => by linarith [hA i],?_⟩
  funext t q
  apply sum_congr rfl
  intro i _
  rw [show width (A i) (1/2) (t+s) = width (A i+2*s) (1/2) t by unfold width;ring]

theorem delayed_bound (hs : 0≤s) (hx : 0<x) (hy : x<y) (valid : Realized F) :
    angle s x y F ^ 2 ≤ price x y * well F s := by
  let G : Flow := fun t => F (t+s)
  have vg : Realized G := shifted hs valid
  have eq : angle 0 x y G = angle s x y F := by
    unfold angle turn G
    rw [zero_add,zero_add,add_comm s x,add_comm s y]
    exact intervalIntegral.integral_comp_add_right (fun t => F t 0) s
  have p : well G 0 = well F s := by simp [well,innerP,G]
  have pos : 0 < price x y := by
    have yp := hx.trans hy
    unfold price
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hy)) (by positivity)
  have h := well_nonneg (G+(-(angle s x y F / price x y)) • kernel 0 x y) 0
  rw [square le_rfl hx hy vg,p,eq] at h
  field_simp at h
  nlinarith only [h]

def admitted (s x y k : ℝ) (W : World) :=
  reading s W ≤ k^2*price x y ∧ k*price x y ≤ angle s x y W.val

def candidate (hs : s<x) (hy : x<y) (k : ℝ) : World :=
  ⟨k • kernel s x y,times k (real_kernel hs hy)⟩

theorem exact_record (hs : 0≤s) (hx : s<x) (hy : x<y) (k : ℝ) :
    reading s (candidate hx hy k) = k^2*price x y ∧
    angle s x y (candidate hx hy k).val = k*price x y := by
  have n := norm_kernel hs hx hy
  have a : angle s x y (kernel s x y) = price x y := by
    rw [←cross hs hx hy (real_kernel hx hy)]
    exact n
  constructor
  · rw [←n,reading,candidate]
    unfold well innerP
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [show ∀ q, k*kernel s x y s q*(k*kernel s x y s q) =
      k^2*(kernel s x y s q*kernel s x y s q) by intro;ring]
    rw [integral_const_mul]
    ring
  · change angle s x y (k • kernel s x y) = _
    rw [←a]
    simp only [angle,turn,Pi.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul]

theorem recovered (hs : 0≤s) (hx : s<x) (hy : x<y) (hk : 0≤k) {W : World}
    (info : admitted s x y k W) {t q : ℝ} (ht : 0≤t) (hq : 0<q) :
    W.val t q = k * kernel s x y t q := by
  have known : well W.val s ≤ k^2*price x y := info.1
  have nonneg := well_nonneg (W.val+(-k) • kernel s x y) s
  have zero : well (W.val+(-k) • kernel s x y) s = 0 := by
    apply le_antisymm _ nonneg
    rw [square hs hx hy W.property]
    linarith only [known,mul_le_mul_of_nonneg_left info.2 hk]
  have ok := plus W.property (times (-k) (real_kernel hx hy))
  have h := zero_slice ok ht (Axis.zero_all ok hs ht (Gauge.zero hs ok zero)) hq
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg] using h

#print axioms legal
#print axioms real_kernel
#print axioms cross
#print axioms norm_kernel
#print axioms square
#print axioms shifted
#print axioms delayed_bound
#print axioms exact_record
#print axioms recovered
end RingLab.Delayed
