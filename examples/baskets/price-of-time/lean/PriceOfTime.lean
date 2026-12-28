import OneDigit
noncomputable section
namespace PriceOfTime
open ClockAlgebra ClockRank Crossings OneDigit
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192


def otherDen : Q :=
  mkQ 4 0 4

def alternative (w a : K) :=
  mkQ (2*w-a) 1 (2*w)

def A (b : K) :=
  4*(b*b+1)

def B (a b : K) :=
  -8*(a*b+1)

def C (a : K) :=
  4*(a*a+1)

def D (a b : K) :=
  a-b

def E (a b : K) :=
  b-a

def oval (a b x y : K) :=
  A b*x*x+B a b*x*y+C a*y*y+D a b*x+E a b*y

def disc (a b : K) :=
  B a b*B a b-4*A b*C a

def det (a b : K) :=
  B a b*D a b*E a b-A b*E a b*E a b-C a*D a b*D a b

def ExactReports (k : K) (p d ref : Q) :=
  ∀ t : K, 0 ≤ t → t ≤ 1 → ∀ i : Int, Seen i (wave k ref base t) ↔ Seen i (wave k p d t)
def Rising (p d : Q) :=
  ∀ a b : K, 0 ≤ a → a<b → b ≤ 1 → ratio p d a < ratio p d b

theorem legal_law : Legal otherDen := by
  intro t _ _
  norm_num [val,otherDen,mkQ,qa,qb,qc];nlinarith [sq_nonneg t]

theorem position_law (w a t : K) :
    ratio (alternative w a) otherDen t = w/2+(t-a)/(4*(1+t*t)) := by
  have h : 0<1+t*t := by nlinarith [sq_nonneg t]
  norm_num [ratio,alternative,otherDen,mkQ,val,qa,qb,qc]
  have z : 4+4*t*t≠0 := by linarith
  field_simp;ring

theorem rising_law (w t : K) (lo : 0<t) : Rising (alternative w t) otherDen := by
  intro a b ha ab hb
  have p : 0<4*(1+a*a) := by nlinarith [sq_nonneg a]
  have q : 0<4*(1+b*b) := by nlinarith [sq_nonneg b]
  rw [position_law,position_law,add_lt_add_iff_left,div_lt_div_iff₀ p q]
  have z : 0<1-a*b+t*(a+b) := by
    have m := mul_nonneg ha (show 0≤1-b by linarith)
    have n := mul_pos lo (show 0<a+b by linarith)
    linarith
  have j := mul_pos (show 0<b-a by linarith) z
  linarith

theorem ellipse_law (a b t : K) :
    oval a b (ratio (alternative 1689 a) otherDen t-1689/2)
      (ratio (alternative (-173) b) otherDen t-(-173)/2) = 0 := by
  have h : 0<1+t*t := by nlinarith [sq_nonneg t]
  rw [position_law,position_law,add_sub_cancel_left,add_sub_cancel_left]
  unfold oval A B C D E
  field_simp;ring

theorem type_law (a b : K) (h : b<a) : disc a b < 0 ∧ det a b ≠ 0 := by
  have d : disc a b = -64*(a-b)^2 := by unfold disc A B C;ring
  have f : det a b = -4*(a-b)^4 := by unfold det A B C D E;ring
  have nz : 0<a-b := by linarith
  rw [d,f];constructor
  · have pos : 0<(a-b)^2 := by positivity
    linarith
  · exact mul_ne_zero (by norm_num) (by positivity)

theorem step_law (w a t : K) (ua : 0<a) (av : a<1) (ht : 0 ≤ t) (hi : t ≤ 1) :
    w-2 < wave 1 (alternative w a) otherDen t ∧ wave 1 (alternative w a) otherDen t < w+2 ∧
    (wave 1 (alternative w a) otherDen t ≤ w ↔ t ≤ a) ∧
    (w ≤ wave 1 (alternative w a) otherDen t ↔ a ≤ t) := by
  have p : 0 < 4*(1+t*t) := by nlinarith [sq_nonneg t]
  have l : -1 < (t-a)/(4*(1+t*t)) := by rw [lt_div_iff₀ p];nlinarith [sq_nonneg t]
  have r : (t-a)/(4*(1+t*t)) < 1 := by rw [div_lt_iff₀ p];nlinarith [sq_nonneg t]
  have x : (t-a)/(4*(1+t*t)) ≤ 0 ↔ t ≤ a := by rw [div_le_iff₀ p];constructor <;> intro <;> linarith
  have y : 0 ≤ (t-a)/(4*(1+t*t)) ↔ a ≤ t := by rw [le_div_iff₀ p];constructor <;> intro <;> linarith
  unfold wave;rw [position_law]
  exact ⟨by linarith,by linarith,⟨fun h => x.mp (by linarith),fun v => by have := x.mpr v;linarith⟩,
    ⟨fun h => y.mp (by linarith),fun v => by have := y.mpr v;linarith⟩⟩

theorem labels_law (j : Int) (x : K) (l : 2*Crossings.cast j+1-2<x)
    (r : x<2*Crossings.cast j+1+2) (i : Int) :
    Seen i x ↔ (i=j ∧ x≤2*Crossings.cast j+1) ∨ (i=j+1 ∧ 2*Crossings.cast j+1≤x) := by
  unfold Seen Crossings.cast at *
  constructor
  · rintro ⟨a,b⟩
    have v : (j:K)-1 < i := by linarith
    have w : (i:K)<j+2 := by linarith
    have u : j-1 < i := by exact_mod_cast v
    have z : i<j+2 := by exact_mod_cast w
    have cases : i=j ∨ i=j+1 := by omega
    rcases cases with rfl|rfl
    · exact .inl ⟨rfl,b⟩
    · right;refine ⟨rfl,?_⟩;push_cast at a;linarith
  · rintro (⟨rfl,e⟩|⟨rfl,e⟩) <;> try push_cast
    all_goals constructor <;> linarith

theorem integer_law (j : Int) (ref : Q) (fast : Fast ref) (a : K) (ev : Visit 1 ref j a)
    (zero : 2*Crossings.cast j+1-2 < wave 1 ref base 0)
    (last : wave 1 ref base 1 < 2*Crossings.cast j+1+2) :
    ExactReports 1 (alternative (2*Crossings.cast j+1) a) otherDen ref ∧
    Shared 1 (alternative (2*Crossings.cast j+1) a) otherDen ref := by
  obtain ⟨ua,av,k⟩ := ev
  let w := 2*Crossings.cast j+1
  have bounds (t : K) (l : 0 ≤ t) (r : t ≤ 1) :
      w-2<wave 1 ref base t ∧ wave 1 ref base t<w+2 := by
    constructor
    · rcases l.eq_or_lt with h|h
      · subst t;exact zero
      exact lt_trans zero (wave_law 1 (by norm_num) _ fast 0 t le_rfl h r)
    · rcases r.eq_or_lt with h|h
      · subst t;exact last
      exact lt_trans (wave_law 1 (by norm_num) _ fast t 1 l h le_rfl) last
  have proof : ExactReports 1 (alternative w a) otherDen ref := by
    intro t l r i
    obtain ⟨x0,x1⟩ := bounds t l r
    obtain ⟨v0,v1,u,b⟩ := step_law w a t ua av l r
    rw [labels_law j _ x0 x1,labels_law j _ v0 v1,u,b]
    change (i=j ∧ wave 1 ref base t≤w ∨ i=j+1 ∧ w≤wave 1 ref base t) ↔ _
    have kd : wave 1 ref base a=w := k
    rcases lt_trichotomy t a with h|h|h
    · have s := wave_law 1 (by norm_num) _ fast t a l h av.le
      simp [h.le,not_le_of_gt h,le_of_lt (lt_of_lt_of_eq s kd),not_le_of_gt (lt_of_lt_of_eq s kd)]
    · subst t;simp [kd]
    · have s := wave_law 1 (by norm_num) _ fast a t ua.le h r
      simp [h.le,not_le_of_gt h,le_of_lt (lt_of_eq_of_lt kd.symm s),not_le_of_gt (lt_of_eq_of_lt kd.symm s)]
  refine ⟨proof,?_⟩
  intro t l r
  obtain ⟨x0,x1⟩ := bounds t l r
  rcases le_total (wave 1 ref base t) w with b|b
  · have v := (labels_law _ _ x0 x1 j).mpr (.inl ⟨rfl,b⟩)
    exact ⟨j,v,(proof t l r j).mp v⟩
  · have v := (labels_law j _ x0 x1 (j+1)).mpr (.inr ⟨rfl,b⟩)
    exact ⟨j+1,v,(proof t l r _).mp v⟩

theorem witness_law :
    ∃ a b : K, 0<b ∧ b<a ∧ a<1 ∧
      Match 1 (alternative 1689 a) (alternative (-173) b) otherDen ∧
      ExactReports 1 (alternative 1689 a) otherDen numX ∧
      ExactReports 1 (alternative (-173) b) otherDen numY ∧
      Rising (alternative 1689 a) otherDen ∧ Rising (alternative (-173) b) otherDen ∧
      disc a b < 0 ∧ det a b ≠ 0 ∧
      ratio (alternative 1689 a) otherDen 0 ≠ ratio numX base 0 := by
  have x0 : 1687<wave 1 numX base 0 ∧ wave 1 numX base 0<1689 := by
    norm_num [wave,ratio,numX,base,val,mkQ,qa,qb,qc]
  have x1 : 1689<wave 1 numX base 1 ∧ wave 1 numX base 1<1691 := by
    norm_num [wave,ratio,numX,base,val,mkQ,qa,qb,qc]
  have y0 : -175<wave 1 numY base 0 ∧ wave 1 numY base 0< -173 := by
    norm_num [wave,ratio,numY,base,val,mkQ,qa,qb,qc]
  have y1 : -173<wave 1 numY base 1 ∧ wave 1 numY base 1< -171 := by
    norm_num [wave,ratio,numY,base,val,mkQ,qa,qb,qc]
  have hx : 2*Crossings.cast 844+1=1689 := by norm_num [Crossings.cast]
  have hy : 2*Crossings.cast (-87)+1= -173 := by norm_num [Crossings.cast]
  obtain ⟨a,ax⟩ := visit_law 1 numX 844 (by rw [hx];exact x0.2) (by rw [hx];exact x1.1)
  obtain ⟨b,by0⟩ := visit_law 1 numY (-87) (by rw [hy];exact y0.2) (by rw [hy];exact y1.1)
  have px := integer_law _ _ progress_law.1 a ax (by linarith) (by linarith)
  have py := integer_law _ _ progress_law.2 b by0 (by linarith) (by linarith)
  rw [hx] at px
  rw [hy] at py
  have eqx := ax.2.2.trans hx
  have eqy := by0.2.2.trans hy
  have cut : wave 1 numX base (1/3)<1689 ∧ -173<wave 1 numY base (1/3) := by
    norm_num [wave,ratio,numX,numY,base,val,mkQ,qa,qb,qc]
  have i : 1/3<a := by
    by_contra z
    rcases (le_of_not_gt z).eq_or_lt with h|h
    · rw [h] at eqx;linarith
    · have e := wave_law 1 (by norm_num) _ progress_law.1 _ _ ax.1.le h (by norm_num);linarith
  have j : b<1/3 := by
    by_contra z
    rcases (le_of_not_gt z).eq_or_lt with h|h
    · rw [←h] at eqy;linarith
    · have e := wave_law 1 (by norm_num) _ progress_law.2 _ _ (by norm_num) h by0.2.1.le;linarith
  have shape := type_law a b (lt_trans j i)
  refine ⟨a,b,by0.1,lt_trans j i,ax.2.1,⟨legal_law,px.2,py.2⟩,px.1,py.1,
    rising_law _ _ ax.1,rising_law _ _ by0.1,shape.1,shape.2,?_⟩
  have h := ax.2.1
  rw [position_law]
  norm_num [ratio,numX,base,val,mkQ,qa,qb,qc]
  linarith

theorem exact_law (n : Nat) : Recovers (10^n) ↔ 1 ≤ n := by
  cases n with
  | zero =>
    rw [pow_zero]
    constructor
    · intro h
      obtain ⟨a,b,_,_,_,m,_,_,_,_,_,_,neq⟩ := witness_law
      exact False.elim (neq (h _ _ _ m 0 le_rfl (by norm_num)).1)
    · intro bad;omega
  | succ k => exact ⟨fun _ => by omega,fun _ => sufficient_law k⟩

theorem parent_law (t : K) (lo : 0 ≤ t) (hi : t ≤ 1) :
    let x := ratio numX base t
    let y := ratio numY base t
    290*x*x-1623*x*y-245*y*y-198825*x+274110*y-131857839=0 := by
  have h := (base_law t lo hi).ne'
  intro x y
  unfold x y ratio
  field_simp
  simp only [numX,numY,base,val,qa,qb,qc,mkQ];ring
end PriceOfTime
