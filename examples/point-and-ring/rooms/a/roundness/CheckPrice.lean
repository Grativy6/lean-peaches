import Witness

/-! Tests must succeed on every possible report of the reference profile.
The reported value may have either sign even when speed is nonnegative. -/
noncomputable section
namespace RingLab.Probe.Round
open CleanPeaches.Layer CleanPeaches.CorpusReceipt Real

variable {μ τ h E : ℝ} {n : ℕ} {r e : Fin n → ℝ} {p : Fin n → Circle}

def Test (μ : ℝ) (P : Field → Prop) (r : Fin n → ℝ) (p : Fin n → Circle)
    (e : Fin n → ℝ) :=
  ∀ (v : Field), Admits μ v → ∀ (y : Fin n → ℝ),
    (∀ i, |y i - ref (r i)| ≤ e i) →
    (∀ i, |y i - v (r i) (p i)| ≤ e i) → P v

abbrev State (μ : ℝ) := {v : Field // Admits μ v}

/-- Even observing every nonnegative radius on each listed ray
does not settle perfection. A powered point probe sees less. -/
theorem undecidable_rays (angles : Fin n → Circle) :
    let read := fun v : State 0 ↦ fun i (r : Set.Ici (0:ℝ)) ↦ v.val r.val (angles i)
    let ask := fun v : State 0 ↦ Perfect v.val
    let known : State 0 := ⟨circle,(nominal le_rfl).1⟩
    OpenAt read (fun _ ↦ ()) ask known ∧ ¬Decodes read ask (fun _ ↦ ()) := by
  intro read ask known
  obtain ⟨z,a,lo,hi,eq⟩ := unseen angles
  have result := split z lo hi
  let other : State 0 := ⟨bent z a,result.2.1⟩
  have same : read known=read other := funext fun i ↦ funext fun r ↦ (eq i _ r.property).2.symm
  exact that_does_not_follow (P:=ask) same rfl (nominal le_rfl).2 result.2.2.2.1

theorem no_exact (hr : ∀ i, 0≤r i) (he : ∀ i, 0≤e i) :
    ¬ Test 0 Perfect r p e := by
  obtain ⟨z,a,lo,hi,eq⟩ := unseen p
  have info := split z lo hi
  exact fun test ↦ info.2.2.1 (test _ info.1 (fun i ↦ ref (r i))
    (fun i ↦ by simpa using he i) (fun i ↦ by rw [(eq i _ (hr i)).1];simpa using he i))

/-- If the supplied ceiling does not beat the tolerance, a narrow
excess fits beyond the observed radial values, even with zero error. -/
theorem no_budget (ht : 0<τ) (ts : τ<1) (loose : τ≤μ)
    (hr : ∀ i, 0≤r i) (he : ∀ i, 0≤e i) : ¬Test μ (Close τ) r p e := by
  obtain ⟨v,ad,miss,read⟩ := witness (p:=p) (a:=0) ht ts le_rfl ht.le (by linarith : τ-0≤μ)
    hr he 0 (by intro i; linarith [he i,dist_nonneg (x:=p i) (y:=(0:Circle))])
  intro test
  apply miss
  refine test v ad (fun i ↦ ref (r i)-e i) ?_ read
  intro i
  simp [abs_of_nonneg (he i)]

/-- Any allocation at any nonnegative radii has to meet the angular
cover criterion, with the unobserved peak allowance deducted. -/
theorem necessary_cover (mu : 0≤μ) (ts : τ<1) (tight : μ<τ)
    (hr : ∀ i, 0≤r i) (he : ∀ i, 0≤e i) (test : Test μ (Close τ) r p e) :
    Reliable (τ-μ) 4 p e := by
  rw [reliable_iff (by norm_num) he]
  intro z
  by_contra! miss
  obtain ⟨v,ad,no,read⟩ := witness (by linarith : 0<τ) ts (sub_nonneg.mpr tight.le)
    (by linarith) (by linarith : τ-(τ-μ)≤μ) hr he z miss
  apply no
  refine test v ad (fun i ↦ ref (r i)-e i) ?_ read
  intro i
  simp [abs_of_nonneg (he i)]

/-- Place the same budget on radius two. -/
theorem sufficient_cover (he : ∀ i, 0≤e i) (cover : Reliable (τ-μ) 4 p e) :
    Test μ (Close τ) (fun _ ↦ 2) p e := by
  intro v valid y truth ok
  refine ⟨2,by norm_num,?_⟩
  intro x r z hr
  obtain ⟨i,bound⟩ := (reliable_iff (by norm_num) he).mp cover x
  have a := (abs_le.mp (truth i)).1
  rw [values.2] at a
  have b : y i - v 2 (p i)≤e i := (abs_le.mp (ok i)).2
  linarith [valid.cap r hr z,valid.angular 2 (by norm_num) (p i) x]

def Affordable (μ τ h E : ℝ) :=
  ∃ (n : ℕ) (r : Fin n → ℝ) (p : Fin n → Circle) (J : Fin n → ℝ),
    (∀ i, 0≤r i) ∧ (∀ i, 0<J i) ∧ (∑ i, J i) ≤ E ∧
    Test μ (Close τ) r p (fun i ↦ h/√(J i))

theorem reduce_price (mu : 0≤μ) (ht : 0<τ) (ts : τ<1) (hh : 0<h) :
    Affordable μ τ h E ↔ μ<τ ∧ Funded (τ-μ) 4 h E := by
  constructor
  · rintro ⟨n,r,p,J,hr,hj,cap,test⟩
    have he (i) : 0≤h/√(J i) := by positivity
    have fit : μ<τ := lt_of_not_ge (fun l ↦ no_budget ht ts l hr he test)
    exact ⟨fit,n,p,J,hj,cap,necessary_cover mu ts fit hr he test⟩
  rintro ⟨_,n,p,J,hj,cap,ok⟩
  exact ⟨n,_,p,J,fun _ ↦ by norm_num,hj,cap,sufficient_cover (by intro i;positivity) ok⟩

theorem price (mu : 0≤μ) (ht : 0<τ) (ts : τ<1) (hh : 0<h) :
    Affordable μ τ h E ↔ μ<τ ∧ ∃ N : ℕ, 0<N ∧ 0<slack (τ-μ) 4 N ∧
      4*h^2*N^3/((N:ℝ)*(τ-μ)-2)^2 < E := by
  rw [reduce_price mu ht ts hh,exact_budget (by norm_num) hh]
  apply and_congr_right
  intro _
  apply exists_congr
  intro N
  apply and_congr_right
  intro hn
  apply and_congr_right
  intro hs
  rw [fee_formula hn hs,show (4:ℝ)/2=2 by norm_num]

#print axioms undecidable_rays
#print axioms no_exact
#print axioms no_budget
#print axioms necessary_cover
#print axioms sufficient_cover
#print axioms price
end RingLab.Probe.Round
