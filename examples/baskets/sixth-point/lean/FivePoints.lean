import Exchange
noncomputable section
namespace FivePoints
open SixSamples SixSamples.Poly Exchange
set_option maxHeartbeats 1900000
set_option maxRecDepth 7200



abbrev Line := ℝ × ℝ × ℝ

def touch (l : Line) (p : Point) := linear l.1 l.2.1 l.2.2 p
def live (l : Line) := l.1≠0 ∨ l.2.1≠0
def duo (l m : Line) := lines l.1 l.2.1 l.2.2 m.1 m.2.1 m.2.2
def middle (p q : Point) : Point := ((x p+x q)/2,(y p+y q)/2)

theorem line_law (p q : Point) : ∃ l : Line, live l ∧ touch l p=0 ∧ touch l q=0 := by
  by_cases h : x p=x q
  · refine ⟨(1,0,-x p),.inl (by norm_num),?_,?_⟩
    all_goals simp only [touch,linear];linarith
  · refine ⟨(y p-y q,x q-x p,x p*y q-x q*y p),.inr (by dsimp;exact sub_ne_zero.mpr (Ne.symm h)),?_,?_⟩
    all_goals simp only [touch,linear];ring

theorem midpoint_law (l : Line) (p q : Point) :
    touch l (middle p q) = (touch l p+touch l q)/2 := by
  simp only [touch,middle,linear,x,y];ring

theorem duo_law (l m : Line) (p : Point) : atP (duo l m) p = touch l p * touch m p :=
  lines_law _ _ _ _ _ _ _

theorem product_law (l m : Line) (a : live l) (b : live m) : ¬Vanishes (duo l m) := by
  rintro ⟨u,v,w,_⟩
  simp only [duo,lines,poly] at u v w
  by_cases k : l.1=0
  · have c := a.resolve_left (not_not.mpr k)
    have d := (mul_eq_zero.mp w).resolve_left c
    rw [k,zero_mul,zero_add] at v
    have g := (mul_eq_zero.mp v).resolve_left c
    exact b.elim (fun h => h g) (fun h => h d)
  · have c := (mul_eq_zero.mp u).resolve_left k
    rw [c,mul_zero,add_zero] at v
    have d := (mul_eq_zero.mp v).resolve_left k
    exact b.elim (fun h => h c) (fun h => h d)

def Pass (a b c d e : Point) :=
  ∃ q : Curve, ¬Vanishes q ∧ atP q a=0 ∧ atP q b=0 ∧ atP q c=0 ∧ atP q d=0 ∧ atP q e=0

theorem five_law (a b c d e : Point) : Pass a b c d e := by
  obtain ⟨u,hu,ua,ub⟩ := line_law a b
  obtain ⟨v,hv,vc,vd⟩ := line_law c d
  obtain ⟨w,hw,wa,wc⟩ := line_law a c
  obtain ⟨z,hz,zb,zd⟩ := line_law b d
  by_cases k : touch w b=0
  · obtain ⟨m,hm,md,me⟩ := line_law d e
    exact ⟨duo w m,product_law _ _ hw hm,by simp [duo_law,wa,k,wc,md,me]⟩
  by_cases j : touch z a=0
  · obtain ⟨m,hm,mc,me⟩ := line_law c e
    exact ⟨duo z m,product_law _ _ hz hm,by simp [duo_law,j,zb,mc,zd,me]⟩
  let f := duo u v
  let g := duo w z
  by_cases h : atP f e=0
  · refine ⟨f,product_law _ _ hu hv,?_⟩
    simp [f,duo_law,ua,ub,vc,vd]
    simpa [f,duo_law] using h
  let r := -(atP g e)/atP f e
  let q := update g f r
  have e0 : atP q e=0 := by rw [show q=update g f r from rfl,update_law];unfold r;field_simp;ring
  have nz : ¬Vanishes q := by
    intro bad
    have hm := zero_law _ bad (middle a b)
    change atP (update g f r) _ = 0 at hm
    rw [update_law] at hm
    have fe : atP f (middle a b)=0 := by
      unfold f;rw [duo_law,midpoint_law,ua,ub];ring
    have we : touch w (middle a b)≠0 := by rw [midpoint_law,wa];simpa using k
    have ze : touch z (middle a b)≠0 := by rw [midpoint_law,zb];simpa using j
    rw [fe,mul_zero,add_zero] at hm
    exact (mul_ne_zero we ze) ((duo_law w z _).symm.trans hm)
  refine ⟨q,nz,?_,?_,?_,?_,e0⟩
  · simp [q,update_law,g,f,duo_law,ua,wa]
  · simp [q,update_law,g,f,duo_law,ub,zb]
  · simp [q,update_law,g,f,duo_law,vc,wc]
  · simp [q,update_law,g,f,duo_law,vd,zd]
end FivePoints
