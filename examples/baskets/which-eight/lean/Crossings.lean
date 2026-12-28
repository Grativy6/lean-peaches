import ClockRank
noncomputable section
namespace Crossings
open ClockAlgebra ClockRank
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
def cast (j : Int) : ℝ := j

def wave (k : K) (p d : Q) (t : K) :=
  2*k*ratio p d t

def swing (k : K) (p d : Q) (w t : K) :=
  2*k*val p t - w*val d t

def Fast (p : Q) := ∀ a b : K, 0 ≤ a → a<b → b ≤ 1 → ratio p base a < ratio p base b

def Seen (i : Int) (z : K) := 2*cast i-1 ≤ z ∧ z ≤ 2*cast i+1

def Shared (k : K) (p d ref : Q) := ∀ t : K, 0 ≤ t → t ≤ 1 →
  ∃ i : Int, Seen i (wave k ref base t) ∧ Seen i (wave k p d t)

def Visit (k : K) (ref : Q) (j : Int) (t : K) := 0<t ∧ t<1 ∧ wave k ref base t = 2*cast j+1

theorem progress_law : Fast numX ∧ Fast numY := by
  have pair (a b : K) (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1) :
      ratio numX base a < ratio numX base b ∧ ratio numY base a < ratio numY base b := by
    have ia := base_law a lo (by linarith)
    have ib := base_law b (by linarith) hi
    have h : 0≤a*b := mul_nonneg lo (by linarith)
    have x : val numX b*val base a - val numX a*val base b =
        (b-a)*(1935867249439332575103360+1396028927281660825440*(b+a)+790347494397019608*b*a) := by
      simp only [numX,base,val,mkQ,qa,qb,qc];ring
    have y : val numY b*val base a - val numY a*val base b =
        (b-a)*(792678767355602496974976-271371001489631836128*(b+a)+718412002115353224*b*a) := by
      simp only [numY,base,val,mkQ,qa,qb,qc];ring
    have px := mul_pos (show 0<b-a by linarith) (show
        0<1935867249439332575103360+1396028927281660825440*(b+a)+790347494397019608*b*a by linarith)
    have py := mul_pos (show 0<b-a by linarith) (show
        0<792678767355602496974976-271371001489631836128*(b+a)+718412002115353224*b*a by linarith)
    unfold ratio
    rw [div_lt_div_iff₀ ia ib,div_lt_div_iff₀ ia ib]
    constructor <;> linarith
  exact ⟨fun a b p q r => (pair a b p q r).1,fun a b p q r => (pair a b p q r).2⟩

theorem wave_law (k : K) (pos : 0<k) (p : Q) (fast : Fast p) (a b : K)
    (lo : 0 ≤ a) (ab : a<b) (hi : b ≤ 1) : wave k p base a < wave k p base b :=
  mul_lt_mul_of_pos_left (fast _ _ lo ab hi) (by positivity)

theorem continuous_law (k : K) (p d : Q) (w : K) : Continuous (swing k p d w) := by
  unfold swing val;fun_prop

theorem sign_law (k : K) (p d : Q) (w t : K) (h : Legal d) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (swing k p d w t < 0 ↔ wave k p d t < w) ∧
    (0 < swing k p d w t ↔ w < wave k p d t) ∧
    (swing k p d w t = 0 ↔ wave k p d t = w) := by
  have s := h _ lo hi
  unfold swing wave ratio
  rw [←mul_div_assoc,div_lt_iff₀ s,lt_div_iff₀ s,div_eq_iff s.ne']
  exact ⟨sub_neg,sub_pos,sub_eq_zero⟩

theorem visit_law (k : K) (p : Q) (j : Int)
    (l : wave k p base 0 < 2*cast j+1) (r : 2*cast j+1 < wave k p base 1) :
    ∃ t, Visit k p j t := by
  let u := 2*cast j+1
  have a := (sign_law k p base _ _ base_law le_rfl (by norm_num)).1.mpr l
  have b := (sign_law k p base _ _ base_law (by norm_num) le_rfl).2.1.mpr r
  obtain ⟨t,⟨lo,hi⟩,eq⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (continuous_law k p base u).continuousOn ⟨a.le,b.le⟩
  have v := (sign_law k p base u t base_law lo hi).2.2.mp eq
  exact ⟨t,lt_of_le_of_ne lo (by intro h; rw [←h] at v; exact l.ne v),
    lt_of_le_of_ne hi (by intro h;rw [h] at v;exact r.ne v.symm),v⟩

theorem separate_law (i j : Int) (x y : K) (hx : Seen i x) (hy : Seen i y) :
    (x<2*cast j+1 → y≤2*cast j+1) ∧ (2*cast j+1<x → 2*cast j+1≤y) := by
  obtain ⟨l,h⟩ := hx
  obtain ⟨u,v⟩ := hy
  unfold cast at *
  by_cases k : i ≤ j
  · have e : (i:K)≤j := by exact_mod_cast k
    constructor <;> intro <;> linarith
  · have e : (j:K)+1≤ i := by exact_mod_cast (show j+1≤ i by omega)
    constructor <;> intro <;> linarith

theorem seam_law (g : K → K) (t : K) (ct : Continuous g) (l : 0<t) (r : t<1)
    (before : ∀ s, 0 ≤ s → s<t → g s ≤ 0) (after : ∀ s, t<s → s ≤ 1 → 0 ≤ g s) :
    g t = 0 := by
  have a := before 0 le_rfl l
  have b := after 1 r le_rfl
  rcases lt_trichotomy (g t) 0 with p|p|p
  · obtain ⟨s,⟨lo,hi⟩,e⟩ := intermediate_value_Icc r.le ct.continuousOn
      (show g t / 2 ∈ Set.Icc (g t) (g 1) from ⟨by linarith,by linarith⟩)
    have f := after s (lt_of_le_of_ne lo (by intro eq;rw [←eq] at e;linarith)) hi
    linarith
  · exact p
  · obtain ⟨s,⟨lo,hi⟩,e⟩ := intermediate_value_Icc l.le ct.continuousOn
      (show g t / 2 ∈ Set.Icc (g 0) (g t) from ⟨by linarith,by linarith⟩)
    have f := before s lo (lt_of_le_of_ne hi (by intro eq;rw [eq] at e;linarith))
    linarith

theorem forced_law (k : K) (pos : 0<k) (p d ref : Q)
    (h : Legal d) (f : Fast ref) (agree : Shared k p d ref)
    (j : Int) (t : K) (ev : Visit k ref j t) : cross p ref d t=0 := by
  obtain ⟨l,r,atT⟩ := ev
  have same : swing k p d (2*cast j+1) t = 0 := by
    apply seam_law _ t (continuous_law _ _ _ _) l r
    · intro s hs st
      obtain ⟨i,u,v⟩ := agree s hs (by linarith)
      have e := wave_law _ pos _ f s t hs st r.le
      rw [atT] at e
      have a := (separate_law _ j _ _ u v).1 e
      exact le_of_not_gt (fun bad => (not_lt.mpr a) ((sign_law _ _ _ _ _ h hs (by linarith)).2.1.mp bad))
    · intro s ts hs
      obtain ⟨i,u,v⟩ := agree s (by linarith) hs
      have e := wave_law _ pos _ f t s l.le ts hs
      rw [atT] at e
      have a := (separate_law _ j _ _ u v).2 e
      exact le_of_not_gt (fun bad => (not_lt.mpr a) ((sign_law _ _ _ _ _ h (by linarith) hs).1.mp bad))
  have m := (sign_law _ _ _ _ _ h l.le r.le).2.2.mp same
  have eq := mul_left_cancel₀ (show 2*k≠0 by positivity)
      (show 2*k*ratio p d t=2*k*ratio ref base t from m.trans atT.symm)
  unfold ratio at eq
  exact sub_eq_zero.mpr ((div_eq_div_iff (h t l.le r.le).ne' (base_law t l.le r.le).ne').mp eq)

theorem ordered_law (k : K) (pos : 0<k) (ref : Q) (fast : Fast ref) (i j : Int)
    (ij : i<j) (t u : K) (p : Visit k ref i t) (q : Visit k ref j u) : t<u := by
  obtain ⟨l,r,a⟩ := p
  obtain ⟨s,v,b⟩ := q
  have z : 2*cast i+1 < 2*cast j+1 := by
    have m : (i:K)<j := by exact_mod_cast ij
    unfold cast;linarith
  rcases lt_trichotomy t u with m|m|m
  · exact m
  · subst t;linarith
  · have e := wave_law k pos ref fast u t s.le m r.le;linarith
end Crossings
