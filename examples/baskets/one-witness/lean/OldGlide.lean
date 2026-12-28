import OldMotionArc
noncomputable section
namespace OldGlide
open OldLens OldCommonCell OldLattice OldSamePoint OldMotionArc
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def linear (a b x u t : K) :=
  x + (t-a)*((u-x)/(b-a))

def before (c t : K) :=
  (t+c-abs (t-c))/2

def after (c t : K) :=
  (t+c+abs (t-c))/2

def Gap (view : Plan) (x u : K) := ∃ j : Int, ShowCut view j ∧ x < wall j ∧ wall j < u
def Rising (a b : K) (f : K → K) :=
  ∀ s t : K, a ≤ s → s<t → t ≤ b → f s<f t
def Travel (view : Plan) (a b x u : K) :=
  ∃ f : K → K, Continuous f ∧ f a = x ∧ f b = u ∧ Rising a b f ∧
    ∀ t : K, a ≤ t → t ≤ b → MatchAt view t (f t) (height (f t))

theorem within_law {view : Plan} (x u y v t z : K) (p : Same view x u) (q : Same view y v)
    (free : ¬Gap view x y) (a : x<t) (b : t<y) (c : u<z) (d : z<v) : Same view t z := by
  intro i kept
  by_cases h : wall i ≤ x
  · have f := (p i kept).2.mp h
    constructor <;> constructor <;> intro <;> linarith
  · have g : y ≤ wall i := le_of_not_gt (fun m => free ⟨i,kept,lt_of_not_ge h,m⟩)
    have f := (q i kept).1.mp g
    constructor <;> constructor <;> intro <;> linarith

theorem linear_law (a b x u : K) (h : a<b) (w : x<u) :
    Continuous (linear a b x u) ∧ linear a b x u a = x ∧ linear a b x u b = u ∧
    Rising a b (linear a b x u) := by
  have p : 0 < b-a := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · unfold linear;fun_prop
  · unfold linear;ring
  · unfold linear;field_simp;ring
  · intro s t _ st _
    have j := mul_pos (show 0<t-s by linarith) (div_pos (show 0<u-x by linarith) p)
    unfold linear;linarith

theorem straight_law {view : Plan} (a b x y u v : K)
    (lo : 0 ≤ a) (ab : a<b) (hi : b ≤ 1)
    (p : MatchAt view a x y) (q : MatchAt view b u v) (xu : x<u)
    (gx : ¬Gap view (posX a) (posX b)) (gy : ¬Gap view (posY a) (posY b)) : Travel view a b x u := by
  obtain ⟨cf,l,r,inc⟩ := linear_law a b x u ab xu
  refine ⟨_,cf,l,r,inc,?_⟩
  intro t left right
  by_cases h : t=a
  · rw [h,l,height_law _ _ p.1];exact p
  by_cases k : t=b
  · rw [k,r,height_law _ _ q.1];exact q
  have at0 : a<t := lt_of_le_of_ne left (Ne.symm h)
  have tb : t<b := lt_of_le_of_ne right k
  obtain ⟨lx,ly⟩ := progress_law a t lo at0 (by linarith)
  obtain ⟨rx,ry⟩ := progress_law t b (by linarith) tb hi
  have f := inc a t le_rfl at0 right
  have g := inc t b left tb le_rfl
  rw [l] at f
  rw [r] at g
  obtain ⟨ok,ll,rr⟩ := between_law _ _ _ _ _ p.1 q.1 f g
  exact ⟨ok,within_law _ _ _ _ _ _ p.2.1 q.2.1 gx lx rx f g,
    within_law _ _ _ _ _ _ p.2.2 q.2.2 gy ly ry ll rr⟩

def glue (f g : K → K) (c t : K) := f (before c t) + g (after c t) - f c

theorem join_law (f g : K → K) (c : K) (hf : Continuous f) (hg : Continuous g) (e : f c=g c) :
    Continuous (glue f g c) ∧ (∀ t, t ≤ c → glue f g c t = f t) ∧
      (∀ t, c ≤ t → glue f g c t = g t) := by
  refine ⟨?_,?_,?_⟩
  · unfold glue before after
    fun_prop
  · intro t h
    have eq : abs (t-c) = c-t := by rw [abs_of_nonpos (by linarith)];ring
    unfold glue before after
    rw [eq,show (t+c-(c-t))/2=t by ring,show (t+c+(c-t))/2=c by ring,e];ring
  · intro t h
    unfold glue before after
    rw [abs_of_nonneg (by linarith),show (t+c-(t-c))/2=c by ring,show (t+c+(t-c))/2=t by ring];ring

theorem glue_law {view : Plan} (a c b x u z : K) (ac : a<c) (cb : c<b)
    (p : Travel view a c x u) (q : Travel view c b u z) : Travel view a b x z := by
  obtain ⟨f,hf,fa,fc,if0,mf⟩ := p
  obtain ⟨g,hg,gc,gb,ig,mg⟩ := q
  obtain ⟨ct,l,r⟩ := join_law f g c hf hg (fc.trans gc.symm)
  refine ⟨glue f g c,ct,(l _ ac.le).trans fa,(r _ cb.le).trans gb,?_,?_⟩
  · intro i j ai ij jb
    by_cases h : j ≤ c
    · rw [l _ (le_trans ij.le h),l _ h]
      exact if0 _ _ ai ij h
    by_cases k : c ≤ i
    · rw [r _ k,r _ (le_trans k ij.le)]
      exact ig _ _ k ij jb
    have ic : i<c := by linarith
    have cj : c<j := by linarith
    rw [l _ ic.le,r _ cj.le]
    exact lt_trans (if0 _ _ ai ic le_rfl) (by rw [fc,←gc]; exact ig _ _ le_rfl cj jb)
  · intro t lo hi
    rcases le_total t c with tl|th
    · rw [l _ tl];exact mf _ lo tl
    · rw [r _ th];exact mg _ th hi
end OldGlide
