import UniqueFit
import Mathlib.RingTheory.PowerSeries.Basic
open Window.EvenRoot Window.Scale Finset
open Window.Turn (coeff)
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace QuietFit

def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def matchesAt (p : Nat → Int) (r s : Nat) :=
  ∃ f : Nat → Int, f 0=s ∧ ∀ i≤r, conv f i=(s:Int)^2*p i
def fee (m r : Nat) := if m%2=0 then 1 else part r
def input (m : Nat) := coeff (2*m)
def factor (a b : Nat) := a ∣ b
def congruent (d : Nat) (p q : Nat → Int) (i : Nat) := (d:Int) ∣ p i - q i
def monic (p : Nat → Int) := p 0=1
def allSeries (P : (Nat → Int) → Prop) := ∀ p, P p
def unitRow (i : Nat) : Int := if i=0 then 1 else 0
def tilted (i : Nat) : Int := if i=0 then 1 else if i=1 then 2 else 0
def fit (p f : Nat → Int) (r s : Nat) := f 0=s ∧ ∀ i≤r, conv f i=(s:Int)^2*p i
def allZ (P : Int → Prop) := ∀ x, P x
def sample (r t s : Nat) (f : Nat → Int) (x : Int) :=
  (t:Int) ∣ (s:Int)*Window.Turn.form (r-r%2) f x

def Same : Nat → Nat → Prop :=
fun d r => allSeries (fun p => allSeries (fun q => implies (monic p) (implies (monic q)
  (implies (allN (fun i => implies (leN i r) (congruent d p q i)))
    (allN (fun s => iffP (matchesAt p r s) (matchesAt q r s)))))))

def OriginalLaw : Prop :=
allN (fun m => allN (fun s => implies (ltN 0 s)
   (iffP (matchesAt (input m) m s) (factor (fee m m) s))))

def PrefixLaw : Prop :=
allN (fun m => allN (fun r => allN (fun s => implies (leN r m) (implies (ltN 0 s)
   (iffP (matchesAt (input m) r s) (factor (fee m r) s))))))

def SampleLaw : Prop :=
allN (fun m => allN (fun r => allN (fun t => allN (fun s =>
 allSeries (fun f => allZ (fun x =>
   implies (leN r m) (implies (ltN 0 t) (implies (ltN 0 s)
     (implies (fit (input m) f r t)
       (iffP (sample r t s f x) (matchesAt (input m) r s)))))))))))

def FourLaw : Prop :=
allN (fun r => Same 4 r)

def TwoLaw : Prop :=
both (negP (Same 2 2)) (both (matchesAt unitRow 2 1)
  (both (negP (matchesAt tilted 2 1)) (matchesAt tilted 2 2)))

private theorem forced {r m s : Nat} {f : Nat → Int} (pos : 0<s) (limit : r≤m)
    (H : fit (input m) f r s) : ∀ i≤r, D m*f i=(s:Int)*coeffRoot m i := by
  obtain ⟨head,sq⟩ := H
  have matchAt : ∀ j≤r, conv (fun t => D m*f t) j=conv (fun t => (s:Int)*coeffRoot m t) j := by
    intro j J
    rw [multiply,multiply,sq j J,fixed_product _ _ (J.trans limit)]
    unfold input
    ring
  have equal := Window.Scale.square_unique
    (f:=fun i => D m*f i) (g:=fun i => (s:Int)*coeffRoot m i)
    (by rw [head];exact mul_ne_zero (positive_scale _).ne' (by positivity))
    (by rw [head,top,mul_comm]) matchAt
  exact equal

private theorem prefix_eq {r m s : Nat} (pos : 0<s) (limit : r≤m) :
    matchesAt (input m) r s ↔ ∀ i≤r, D m ∣ (s:Int)*coeffRoot m i := by
  constructor
  · rintro ⟨f,H⟩ i lo
    exact ⟨f i,(forced pos limit H i lo).symm⟩
  · intro H
    refine ⟨scaled m s, ?_, ?_⟩
    · rw [scaled,top,Int.mul_ediv_cancel _ (positive_scale _).ne']
    intro i lo
    apply mul_left_cancel₀ (pow_ne_zero 2 (positive_scale m).ne')
    unfold input
    rw [←multiply,mul_left_comm (D m^2),←fixed_product _ _ (lo.trans limit),←multiply]
    unfold conv
    apply sum_congr rfl
    intro j J
    have := mem_range.mp J
    have value (x : Nat) (le : x≤r) : D m*scaled m s x=(s:Int)*coeffRoot m x :=
      Int.mul_ediv_cancel' (H x le)
    dsimp only
    rw [value _ (by omega : j≤r),value _ (by omega : i-j≤r)]

private theorem even_place (r : Nat) :
    (r-r%2)%2=0 ∧ ∃ a : Int, Odd a ∧ (r.factorial : Int)=a*(r-r%2).factorial := by
  by_cases E : r%2=0
  · rw [E,Nat.sub_zero]
    exact ⟨E,1,by decide,by simp⟩
  cases r with
  | zero => exact False.elim (E rfl)
  | succ n =>
    rw [show (n+1)%2=1 by omega,Nat.add_sub_cancel]
    refine ⟨by omega,↑(n+1),?_,?_⟩
    · exact_mod_cast (Nat.odd_iff.mpr (by omega : (n+1)%2=1))
    · rw [Nat.factorial_succ,Nat.cast_mul]

private theorem odd_part {r m s : Nat} (limit : r≤m) (odd : m%2=1) :
    (∀ i≤r, D m ∣ (s:Int)*coeffRoot m i) ↔ part r ∣ s := by
  constructor
  · intro H
    let e := r-r%2
    have E : e≤r := Nat.sub_le _ _
    obtain ⟨even,a,A,T⟩ := even_place r
    change e%2=0 at even
    change (r.factorial:Int)=a*e.factorial at T
    obtain ⟨z,Q⟩ := Window.Scale.scaled_parity odd e (E.trans limit)
    unfold jet alt at Q
    rw [ite_eq_left even] at Q
    obtain ⟨c,C⟩ := H e E
    have rem : (r.factorial:Int)*c=(s:Int)*((1+2*z)*a) := by
      apply mul_left_cancel₀ (positive_scale m).ne'
      rw [T]
      linear_combination -a*(e.factorial:Int)*C + (s:Int)*a*Q
    have unit : Odd ((1+2*z)*a) := Odd.mul ⟨z,by ring⟩ A
    apply Int.natCast_dvd_natCast.mp
    rw [part,Nat.cast_pow,Nat.cast_ofNat]
    apply Window.Scale.drop_odd unit
    rw [← rem]
    have B : part r ∣ r.factorial := ⟨other r,(split_factorial r).symm⟩
    exact dvd_mul_of_dvd_left (by exact_mod_cast B) _
  · rintro ⟨s,rfl⟩ i I
    obtain ⟨z,Q⟩ := Window.Scale.scaled_parity odd i (I.trans limit)
    obtain ⟨x,X⟩ : (i.factorial:Int) ∣ (r.factorial:Int) := by
      exact_mod_cast Nat.factorial_dvd_factorial I
    unfold jet at Q
    have T : D m ∣ (r.factorial:Int)*coeffRoot m i :=
      ⟨x*(alt i+2*z),by rw [X];linear_combination x*Q⟩
    have unit : Odd (other r:Int) := by exact_mod_cast other_odd r
    rw [Nat.cast_mul,mul_right_comm]
    apply dvd_mul_of_dvd_left
    rw [old_power] at T ⊢
    apply Window.Scale.drop_odd unit
    rw [mul_right_comm, ← Nat.cast_mul,split_factorial]
    exact T

private theorem prior_factor {i r : Nat} (H : i<r-r%2) :
    (2:Int)*i.factorial ∣ (r.factorial:Int) := by
  by_cases wide : i+2≤r
  · exact factorial_step wide
  have A : r%2=0 := by omega
  have F : r.factorial=r*i.factorial := by
    rw [show r=i+1 by omega]
    exact Nat.factorial_succ _
  have T : 2*i.factorial ∣ r.factorial := F.symm ▸ mul_dvd_mul_right (by omega : 2∣r) _
  exact_mod_cast T

private theorem odd_read {m r t : Nat} {f : Nat → Int} (x : Int)
    (odd : m%2=1) (limit : r≤m) (pos : 0<t) (H : fit (input m) f r t) :
    ∃ a : Int, Odd a ∧ (r.factorial:Int)*Window.Turn.form (r-r%2) f x=(t:Int)*a := by
  let e := r-r%2
  have E : e≤r := Nat.sub_le _ _
  have weight (i : Nat) (I : i≤r) :
      ∃ z : Int, (i.factorial:Int)*f i=(t:Int)*(alt i+2*z) := by
    obtain ⟨z,Z⟩ := scaled_parity odd i (I.trans limit)
    unfold jet at Z
    refine ⟨z,?_⟩
    apply mul_left_cancel₀ (positive_scale m).ne'
    linear_combination (i.factorial:Int)*forced pos limit H i I + (t:Int)*Z
  have rest : 2*(t:Int) ∣ (r.factorial:Int) * ∑ i ∈ range e, f i*x^(e-i) := by
    rw [mul_sum]
    apply Finset.dvd_sum
    intro i I
    have L : i<e := mem_range.mp I
    obtain ⟨z,Z⟩ := weight i (L.le.trans E)
    obtain ⟨c,C⟩ := prior_factor L
    rw [←mul_assoc]
    apply dvd_mul_of_dvd_left
    exact ⟨c*(alt i+2*z),by rw [C];linear_combination 2*c*Z⟩
  obtain ⟨c,C⟩ := rest
  obtain ⟨even,b,B,T⟩ := even_place r
  obtain ⟨z,Z⟩ := weight e E
  unfold alt at Z
  rw [ite_eq_left even] at Z
  refine ⟨b*(1+2*z)+2*c,?_,?_⟩
  · obtain ⟨u,U⟩ := B
    exact ⟨u+z+2*u*z+c,by rw [U];ring⟩
  · change (r.factorial:Int)*Window.Turn.form e f x=_
    rw [Window.Turn.form,sum_range_succ,Nat.sub_self,pow_zero,mul_one,mul_add,C]
    change (r.factorial:Int)=b*e.factorial at T
    rw [T]
    linear_combination b*Z

private theorem coeff_pair (a b : Nat → Int) (n : Nat) :
    PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b) = cross a b n := by
  rw [PowerSeries.coeff_mul, cross_symm, cross]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i*b j)]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem pair_series (a b : Nat → Int) :
    PowerSeries.mk (cross a b)=PowerSeries.mk a * PowerSeries.mk b := by
  ext i
  rw [PowerSeries.coeff_mk,coeff_pair]

private theorem square_series (a : Nat → Int) :
    PowerSeries.mk (conv a) = PowerSeries.mk a ^ 2 := by
  rw [show conv a=cross a a by funext n;exact (self_cross _ _).symm,pair_series,pow_two]

private theorem compose (a b : Nat → Int) : conv (cross a b)=cross (conv a) (conv b) := by
  have form : PowerSeries.mk (conv (cross a b)) = PowerSeries.mk (cross (conv a) (conv b)) := by
    rw [square_series,pair_series,pair_series,square_series,square_series]
    ring
  funext i
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff i) form

private theorem unit_mul (a : Nat → Int) (n : Nat) : cross a unitRow n=a n := by
  rw [cross,sum_range_succ']
  simp [unitRow]

private theorem basis (i : Nat) : conv unitRow i=unitRow i := by
  rw [←self_cross,unit_mul]

private theorem residue (p h : Nat → Int) (i : Nat) :
    4 ∣ cross p (conv (fun j => unitRow j + 2*h j)) i - p i := by
  have A : 4 ∣ cross p (conv (fun j => unitRow j + 2*h j)) i - cross p unitRow i := by
    rw [cross,cross,←sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [←mul_sub,←basis j]
    exact dvd_mul_of_dvd_right (Window.Scale.double_change unitRow h j) _
  rwa [unit_mul] at A

private theorem set_one {a b p : Nat → Int} (n : Nat) (lead : p 0=1)
    (before : ∀ i≤n, a i=b i) (topA : a 0=1) :
    cross p (conv a) (n+1) - cross p (conv b) (n+1)=2*(a (n+1)-b (n+1)) := by
  have pre : ∀ i≤n, conv a i=conv b i := by
    intro i I
    unfold conv
    apply sum_congr rfl
    intro j J
    have := mem_range.mp J
    rw [before j (by omega),before (i-j) (by omega)]
  have main : mix a n=mix b n := by
    unfold mix
    apply sum_congr rfl
    intro j J
    have := mem_range.mp J
    rw [before (j+1) (by omega),before (n-j) (by omega)]
  rw [cross,cross,sum_range_succ,sum_range_succ (fun j => p (n+1-j)*conv b j)]
  have earlier : ∑ j ∈ range (n+1), p (n+1-j)*conv a j =
      ∑ j ∈ range (n+1), p (n+1-j)*conv b j := by
    apply sum_congr rfl
    intro j J
    rw [pre j (Nat.le_of_lt_succ (mem_range.mp J))]
  rw [earlier,Nat.sub_self,lead,same_head,same_head,main,←before 0 (by omega),topA]
  ring

private def twist (h : Nat → Int) (n : Nat) := unitRow n + 2*h n

private theorem lift_unit {p q : Nat → Int} (P : p 0=1) (Q : q 0=1) (r : Nat)
    (agree : ∀ i≤r, (4:Int) ∣ q i-p i) :
    ∃ h : Nat → Int, h 0=0 ∧ ∀ i≤r, cross p (conv (twist h)) i=q i := by
  induction r with
  | zero =>
    refine ⟨fun _ => 0,rfl,?_⟩
    intro i I
    rw [show i=0 by omega]
    simp [cross,conv,twist,unitRow,P,Q]
  | succ n ih =>
    obtain ⟨h,H,T⟩ := ih (fun i I => agree i (by omega))
    have delta : (4:Int) ∣ q (n+1)-cross p (conv (twist h)) (n+1) := by
      rw [show q (n+1)-cross p (conv (twist h)) (n+1) =
        (q (n+1)-p (n+1))-(cross p (conv (twist h)) (n+1)-p (n+1)) by ring]
      exact dvd_sub (agree _ le_rfl) (residue p h _)
    obtain ⟨z,Z⟩ := delta
    let g (i : Nat) := if i=n+1 then h i+z else h i
    have G : g 0=0 := by simp [g,H]
    have fixed : ∀ i≤n, twist g i=twist h i := by
      intro i I
      simp [twist,g,show i≠n+1 by omega]
    refine ⟨g,G,?_⟩
    intro i I
    rcases I.eq_or_lt with EQ|L
    · subst i
      have paid := set_one n P fixed (by simp [twist,unitRow,G])
      have change : twist g (n+1) = twist h (n+1)+2*z := by
        simp only [twist,g,ite_true]
        ring
      rw [change] at paid
      omega
    · rw [←T i (by omega)]
      unfold cross
      apply sum_congr rfl
      intro k K
      have := mem_range.mp K
      congr 1
      unfold conv
      apply sum_congr rfl
      intro j J
      have := mem_range.mp J
      rw [fixed j (by omega),fixed (k-j) (by omega)]

private theorem carry {p q : Nat → Int} (P : p 0=1) (Q : q 0=1) {r s : Nat}
    (agree : ∀ i≤r, (4:Int) ∣ q i-p i) (old : matchesAt p r s) :
    matchesAt q r s := by
  obtain ⟨f,F,T⟩ := old
  obtain ⟨h,H,G⟩ := lift_unit P Q r agree
  refine ⟨cross f (twist h),?_,?_⟩
  · simp [cross,twist,unitRow,H,F]
  intro i I
  rw [compose,←G i I,cross,cross,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [T (i-j) (by omega),mul_assoc]

theorem original_law : OriginalLaw := by
  intro m s P
  exact Window.Scale.any_fit_iff m s P

theorem prefix_law : PrefixLaw := by
  intro m r s R P
  change r≤m at R
  change matchesAt (input m) r s ↔ fee m r ∣ s
  rw [prefix_eq P R]
  by_cases E : m%2=0
  · have K := (Window.Scale.clears_iff m s).mpr
      (by rw [needed,ite_eq_left E];exact one_dvd _)
    rw [fee,ite_eq_left E]
    exact iff_of_true (fun i I => K i (I.trans R)) (one_dvd _)
  rw [fee,ite_eq_right E]
  exact odd_part R (by omega)

theorem sample_law : SampleLaw := by
  intro m r t s f x R T S H
  change r≤m at R
  constructor
  · intro A
    apply (prefix_law m r s R S).mpr
    unfold factor fee
    split
    · exact one_dvd _
    · obtain ⟨u,U,E⟩ := odd_read x (by omega) R T H
      obtain ⟨v,V⟩ := A
      have eq : (s:Int)*u=(r.factorial:Int)*v := by
        apply mul_left_cancel₀ (by exact_mod_cast (show t≠0 from Nat.ne_of_gt T) : (t:Int)≠0)
        linear_combination -(s:Int)*E+(r.factorial:Int)*V
      apply Int.natCast_dvd_natCast.mp
      rw [part,Nat.cast_pow,Nat.cast_ofNat]
      apply Window.Scale.drop_odd U
      rw [eq]
      apply dvd_mul_of_dvd_left
      exact_mod_cast (part_spec r (bits r)).mpr le_rfl
  · intro G
    have B := (prefix_eq S R).mp G
    have F := forced T R H
    unfold sample Window.Turn.form
    rw [mul_sum]
    apply Finset.dvd_sum
    intro i I
    have J : i≤r := by have := mem_range.mp I;omega
    rw [←mul_assoc]
    apply dvd_mul_of_dvd_left
    obtain ⟨a,A⟩ := B i J
    refine ⟨a,?_⟩
    apply mul_left_cancel₀ (positive_scale m).ne'
    linear_combination (s:Int)*F i J + (t:Int)*A

theorem four_law : FourLaw := by
  intro r p q P Q E s
  constructor
  · exact carry P Q (fun i I => dvd_sub_comm.mp (E i I))
  · exact carry Q P (fun i I => E i I)

private theorem trivial_fit : matchesAt unitRow 2 1 := by
  refine ⟨unitRow,rfl,?_⟩
  intro i _
  rw [basis]
  simp

private theorem blocked : ¬ matchesAt tilted 2 1 := by
  rintro ⟨f,F,T⟩
  have A := T 1 (by decide)
  have B := T 2 (by decide)
  norm_num [conv,Finset.sum_range_succ,tilted,F] at A B
  have V : f 1=1 := by omega
  rw [V] at B
  omega

theorem two_law : TwoLaw := by
  refine ⟨?_,trivial_fit,blocked,?_⟩
  · intro K
    apply blocked
    have C : ∀ i≤2, congruent 2 unitRow tilted i := by
      intro i I
      interval_cases i <;> unfold congruent <;> decide
    exact (K unitRow tilted rfl rfl C 1).mp trivial_fit
  · refine ⟨fun i => if i≤1 then 2 else -1,rfl,?_⟩
    intro i I
    interval_cases i <;> decide

end QuietFit
