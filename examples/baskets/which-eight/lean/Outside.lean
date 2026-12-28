import OneDigit
import FourRoots
noncomputable section
namespace Outside
open ClockAlgebra ClockRank OneDigit FourRoots
set_option maxHeartbeats 3500000



def Four (f : K → K) :=
  ∃ a b c d : K, 0 ≤ a ∧ a<b ∧ b<c ∧ c<d ∧ d ≤ 1 ∧ f a=0 ∧ f b=0 ∧ f c=0 ∧ f d=0

theorem ends_law :
    ∃ l r : K, l<0 ∧ 1<r ∧ val base l=0 ∧ val base r=0 ∧
       0<val numX l ∧ 0<val numX r ∧ val numY l<0 ∧ 0<val numY r := by
  have cont : Continuous (val base) := by unfold val;fun_prop
  have low : (0:K) ∈ Set.Icc (val base (-1550)) (val base (-1500)) := by
    norm_num [base,val,qa,qb,qc,mkQ]
  have high : (0:K) ∈ Set.Icc (val base 890) (val base 880) := by
    norm_num [base,val,qa,qb,qc,mkQ]
  obtain ⟨l,⟨a,b⟩,p⟩ := intermediate_value_Icc (by norm_num : (-1550:K) ≤ -1500) cont.continuousOn low
  obtain ⟨r,⟨c,d⟩,q⟩ := intermediate_value_Icc' (by norm_num : (880:K) ≤ 890) cont.continuousOn high
  refine ⟨l,r,by linarith,by linarith,p,q,?_,?_,?_,?_⟩
  all_goals simp only [val,numX,numY,mkQ,qa,qb,qc];nlinarith [sq_nonneg (l+1500),sq_nonneg r]

theorem vanishing_law (p u d : Q) (z : Five (cross p u d)) : ∀ t, cross p u d t=0 := by
  unfold cross at *
  simp only [products_law] at *
  obtain ⟨a,b,c,e,f⟩ := quartic_law _ _ _ _ _ z
  intro t
  rw [a,b,c,e,f]
  unfold p4 p3 p2 p1;ring

theorem factor_law (a b c d e : K) (z : Four (p4 a b c d e)) (l r : K) (lo : l<0) (hi : 1<r) :
    (∀ t, p4 a b c d e t=0) ∨ 0 < p4 a b c d e l*p4 a b c d e r := by
  obtain ⟨x,y,u,v,f,g,h,i,j,k1,k2,k3,k4⟩ := z
  have split (t : K) := reduction_law a b c d e x y u v t
  have zero (t : K) (ev : p4 a b c d e t=0) (cut : quartet x y u v t=0) :
      tailPart a b c d e x y u v t=0 := by
    have p := split t;rw [cut] at p;linarith
  have p1 := zero x k1 (by unfold quartet;ring)
  have p2 := zero y k2 (by unfold quartet;ring)
  have p3 := zero u k3 (by unfold quartet;ring)
  have p4 := zero v k4 (by unfold quartet;ring)
  unfold tailPart at p1 p2 p3 p4
  obtain ⟨u1,u2,u3,u4⟩ := cubic_law _ _ _ _ x y u v g h i p1 p2 p3 p4
  have formula (t : K) : ClockAlgebra.p4 a b c d e t=e*quartet x y u v t := by
    rw [split,tailPart,u1,u2,u3,u4];unfold ClockAlgebra.p3 ClockAlgebra.p2 ClockAlgebra.p1;ring
  by_cases m : e=0
  · left;intro t;rw [formula,m];ring
  right
  have q : 0 < quartet x y u v l := by
    rw [reverse_law]
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have t : 0 < quartet x y u v r := by
    unfold quartet
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  rw [formula,formula]
  rw [show e*quartet x y u v l*(e*quartet x y u v r)=e^2*quartet x y u v l*quartet x y u v r by ring]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero m) q) t

theorem dichotomy_law (p u d : Q) (h : Four (cross p u d))
    (l r : K) (lo : l<0) (hi : 1<r) :
    (∀ t, cross p u d t=0) ∨ 0<cross p u d l*cross p u d r := by
  unfold cross at *
  simp only [products_law] at *
  exact factor_law _ _ _ _ _ h l r lo hi

theorem sign_law (p q d : Q) (fx : Four (cross p numX d)) (fy : Four (cross q numY d)) :
    (∀ t, cross p numX d t=0) ∨ (∀ t, cross q numY d t=0) := by
  obtain ⟨l,r,lo,hi,f,g,i,j,k,s⟩ := ends_law
  rcases dichotomy_law _ _ _ fx l r lo hi with a|a
  · exact .inl a
  rcases dichotomy_law _ _ _ fy l r lo hi with b|b
  · exact .inr b
  have link (t : K) (z : val base t=0) :
      cross p numX d t*val numY t=cross q numY d t*val numX t := by
    unfold cross;rw [z];ring
  have u := congrArg₂ (·*·) (link l f) (link r g)
  have v := mul_neg_of_pos_of_neg a (mul_neg_of_neg_of_pos k s)
  have w := mul_pos b (mul_pos i j)
  exfalso;linarith only [u,v,w]

def Triple (f : K → K) := ∃ a b c : K, 0 ≤ a ∧ a<b ∧ b<c ∧ c ≤ 1 ∧ f a=0 ∧ f b=0 ∧ f c=0

theorem triple_law (f : K → K) (t : Triple f) : ThreeOn f := by
  obtain ⟨a,b,c,p,q,r,s,u,v,w⟩ := t
  exact ⟨a,b,c,q,r,⟨(base_law _ p (by linarith)).ne',u⟩,
    ⟨(base_law _ (by linarith) (by linarith)).ne',v⟩,⟨(base_law _ (by linarith) s).ne',w⟩⟩

theorem other_law (p q d : Q) (tx : Triple (cross p numX d)) (ty : Triple (cross q numY d))
    (y : ∀ t, cross q numY d t=0) : Identical p q d := by
  obtain ⟨l,r,lo,hi,f,g,_,_,i,j⟩ := ends_law
  have left (t : K) (h : val base t=0) (ne : val numY t≠0) : cross p numX d t=0 := by
    have yz := y t
    unfold cross at *
    rw [h,mul_zero,zero_sub,neg_eq_zero] at yz
    have v := (mul_eq_zero.mp yz).resolve_left ne
    rw [v,h];ring
  obtain ⟨a,b,c,u,v,w,z,a1,a2,a3⟩ := tx
  exact eight_law _ _ _ ⟨l,a,b,c,r,by linarith,v,w,by linarith,left _ f i.ne,a1,a2,a3,left _ g j.ne'⟩
    (triple_law _ ty)

theorem wall_law (p q d : Q) (tx : Triple (cross p numX d)) (ty : Triple (cross q numY d))
    (fx : Four (cross p numX d)) (fy : Four (cross q numY d)) : Identical p q d := by
  rcases sign_law _ _ _ fx fy with x|y
  · exact eight_law _ _ _ ⟨0,1,2,3,4,by norm_num,by norm_num,by norm_num,by norm_num,x _,x _,x _,x _,x _⟩
      (triple_law _ ty)
  · exact other_law p q d tx ty y
end Outside
