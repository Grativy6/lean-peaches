import Isolated

/-! One issue above the total cap. Count a distinct vector of desk totals
    once. The score is evaluated only on correct minimum-width alphabets. -/
namespace FirstExtra
open Isolated RunNames

def someN (p : Nat → Prop) := ∃ i,p i
def quotient (a b : Nat) := a/b
def residue (a b : Nat) := a%b
def reach : Nat → (Nat → Bool) → Bool
  | 0,_ => false
  | n+1,f => reach n f || f n
def tally : Nat → (Nat → Bool) → Nat
  | 0,_ => 0
  | n+1,f => tally n f + (if f n then 1 else 0)

def InRange : Nat → Nat → Prop :=
fun p r => both (leN three p) (leN two r)

def Optimal : Nat → Nat → Policy → Prop :=
fun p r f => both (Scope p r (Cost p r) f) (Sound p r f)

def Size : Nat → Nat → Nat :=
fun p r => mulN (half r) p

def Slack : Nat → Nat → Nat :=
fun p r => subN (Size p r) p

def Middle : Nat → Nat → Nat :=
fun p r => mulN (spare r) (half (mulN p (subN p one)))

def Partner : Nat → Nat → Policy → Nat → Nat → Nat → Prop :=
fun p r f d i e => both (ltN e p)
  (eqN (f d (subN r (successor i))) (f e i))

def Hit : Nat → Nat → Policy → Nat → Bool :=
fun p r f j => reach p (fun e =>
  sameN (f (residue j p) (subN r (successor (quotient j p)))) (f e (quotient j p)))

def Score : Nat → Nat → Policy → Nat :=
fun p r f => addN (Middle p r) (tally (Size p r) (Hit p r f))

def Late : Nat → Nat → Nat → Nat → Nat :=
fun p q d i => choose (early (Pack p i d) q)
  (Pack p (successor i) (Next p (Next p d))) (Pack p i (Next p d))

def Layout : Nat → Nat → Nat → Policy :=
fun p r q d j => choose (early j (addN (half r) (spare r)))
  (Assign p r d j) (Late p q d (subN r (successor j)))

def ExistsScore : Nat → Nat → Nat → Prop :=
fun p r s => somePolicy (fun f => both (Optimal p r f) (eqN (Score p r f) s))

def MiddleLaw : Prop :=
allN (fun p => allN (fun r => allPolicy (fun f => implies (InRange p r)
  (implies (Optimal p r f) (implies (eqN (spare r) one)
    (allN (fun d => implies (ltN d p) (eqN (f d (half r)) (f zero (half r))))))))))

def PartnerLaw : Prop :=
allN (fun p => allN (fun r => allPolicy (fun f => implies (InRange p r)
  (implies (Optimal p r f) (allN (fun d => allN (fun i =>
    implies (ltN d p) (implies (ltN i (half r))
    (allN (fun e => implies (Partner p r f d i e)
      (both (neN d e) (allN (fun u => implies (Partner p r f d i u) (eqN e u))))))))))))))

def ForcedLaw : Prop :=
allN (fun p => allN (fun r => allPolicy (fun f => implies (InRange p r)
  (implies (Optimal p r f) (allN (fun d => implies (ltN d p)
   (someN (fun e => Partner p r f d (subN (half r) one) e))))))))

def BoundsLaw : Prop :=
allN (fun p => allN (fun r => allPolicy (fun f => implies (InRange p r)
  (implies (Optimal p r f)
    (both (leN (addN (Middle p r) p) (Score p r f))
          (leN (Score p r f) (addN (Middle p r) (Size p r))))))))

def LayoutLaw : Prop :=
allN (fun p => allN (fun r => allN (fun q => implies (InRange p r)
  (implies (leN q (Slack p r)) (Optimal p r (Layout p r q))))))

def TailLaw : Prop :=
allN (fun p => allN (fun r => allN (fun q => implies (InRange p r)
  (implies (leN q (Slack p r)) (allN (fun j => implies (ltN j (Size p r))
    (iffP (eqB (Hit p r (Layout p r q) j) lit) (leN q j))))))))

def ExactLaw : Prop :=
allN (fun p => allN (fun r => allN (fun s => implies (InRange p r)
  (iffP (ExistsScore p r s)
    (both (leN (addN (Middle p r) p) s) (leN s (addN (Middle p r) (Size p r))))))))

def DeskLaw : Prop :=
allN (fun s => iffP (ExistsScore four nine s) (both (leN ten s) (leN s (addN ten (addN ten two)))))

def HeadroomLaw : Prop :=
both (eqN (Cost four ten) (addN ten ten))
  (allN (fun r => iffP (Possible four r (power five)) (leN r (mulN four four))))

private theorem ar {p r : Nat} (a : InRange p r) :
    3 ≤ p ∧ 1 ≤ half r ∧ spare r ≤ 1 ∧ r = half r + half r + spare r := by
  change 3≤p ∧ 2≤r at a
  unfold half spare
  omega

private theorem cost {p r : Nat} (a : InRange p r) : Cost p r = half r * p + spare r := by
  obtain ⟨hp,_,_,z⟩ := ar a
  have v := Nat.mul_le_mul_left (half r) (show 2≤p by omega)
  simp [Cost,zero,choose,sameN,show p ≠ 0 by omega,addN,maxN,mulN]
  omega

private theorem low_rank {p r : Nat} (a : InRange p r) (x : Nat)
    (b : x < half r*p + spare r) :
    x/p < r ∧ (x/p < half r ∨ (spare r = 1 ∧ x/p = half r ∧ x%p = 0)) := by
  obtain ⟨hp,_,_,z⟩ := ar a
  have pos : 0<p := by omega
  by_cases s : x<half r*p
  · have low := (Nat.div_lt_iff_lt_mul pos).mpr s
    exact ⟨by omega,.inl low⟩
  · have e : x = half r*p := by omega
    have t : x/p = half r := by rw [e,Nat.mul_div_cancel _ pos]
    exact ⟨by omega,.inr ⟨by omega,t,by rw [e,Nat.mul_mod_left]⟩⟩

private theorem saturated {p r : Nat} {f : Policy} (a : InRange p r) (o : Optimal p r f)
    (d i : Nat) (hd : d<p) (hi : i<r) :
    ∃ x, x < half r*p + spare r ∧ f d i = f (x%p) (x/p) := by
  obtain ⟨hp,_,b,z⟩ := ar a
  have pos : 0<p := by omega
  let n := half r*p+spare r
  apply Classical.byContradiction
  intro no
  let code := fun j => if j<n then f (j%p) (j/p) else f d i
  have fits : Fits (n+1) n code := by
    intro j _
    unfold code
    change _ < half r*p+spare r
    rw [←cost a]
    split
    · next h => exact o.1 _ _ (Nat.mod_lt _ pos) (low_rank a j h).1
    · exact o.1 _ _ hd hi
  have inj : Separate (n+1) code := by
    intro x y hx hy e
    change code x=code y at e
    unfold ltN at hx hy
    unfold eqN
    unfold code at e
    split at e <;> split at e
    · next u v =>
      obtain ⟨l,c⟩ := low_rank a x u
      obtain ⟨m,g⟩ := low_rank a y v
      have co : Together r (x%p) (x/p) (y%p) (y/p) := by
        refine ⟨l,m,?_⟩
        unfold either eqN leN successor addN
        rcases c with c|⟨_,_,_⟩ <;> rcases g with g|⟨_,_,_⟩ <;> omega
      obtain ⟨w,k⟩ := o.2 _ _ _ _ (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) co e
      unfold eqN at w k
      exact (Nat.mod_add_div x p).symm.trans (by rw [w,k,Nat.mod_add_div])
    · exact (no ⟨x,by assumption,e.symm⟩).elim
    · exact (no ⟨y,by assumption,e⟩).elim
    · omega
  exact Nat.not_succ_le_self n ((capacity_law _ _).mp ⟨code,fits,(label_law _ _).mpr inj⟩)

theorem middle_law : MiddleLaw := by
  intro p r f a o odd d hd
  change spare r=1 at odd
  obtain ⟨_,_,_,z⟩ := ar a
  have hr : half r < r := by omega
  obtain ⟨x,b,e⟩ := saturated a o d _ hd hr
  obtain ⟨l,c⟩ := low_rank a x b
  have hp : 0<p := Nat.zero_lt_of_lt hd
  rcases c with c|⟨_,w,k⟩
  · have co : Together r d (half r) (x%p) (x/p) :=
      ⟨hr,l,.inr (by unfold leN addN successor;omega)⟩
    have u : half r = x/p := (o.2 _ _ _ _ hd (Nat.mod_lt _ hp) co e).2
    omega
  · rw [w,k] at e
    exact e

theorem partner_law : PartnerLaw := by
  intro p r f a o d i hd hi e h
  obtain ⟨_,_,_,z⟩ := ar a
  unfold ltN at hi
  obtain ⟨he,q⟩ := h
  unfold eqN subN successor at q
  constructor
  · intro w
    have co : Together r d (r-(i+1)) e i :=
      ⟨by unfold ltN;omega,by unfold ltN;omega,.inl w⟩
    have t : r-(i+1)=i := (o.2 _ _ _ _ hd he co q).2
    omega
  · rintro u ⟨hu,g⟩
    have co : Together r e i u i :=
      ⟨by unfold ltN;omega,by unfold ltN;omega,.inr (by unfold leN addN successor;omega)⟩
    exact (o.2 _ _ _ _ he hu co (q.symm.trans g)).1

theorem forced_law : ForcedLaw := by
  intro p r f a o d hd
  obtain ⟨hp,_,_,z⟩ := ar a
  let j := half r+spare r
  have late : j<r := by unfold j;omega
  obtain ⟨x,b,e⟩ := saturated a o d j hd late
  obtain ⟨l,c⟩ := low_rank a x b
  have hp' : 0<p := by omega
  have u := Nat.mod_lt x hp'
  rcases c with c|⟨odd,w,k⟩
  · have first : x/p=half r-1 := by
      by_cases v : x/p=half r-1
      · exact v
      · have co : Together r d j (x%p) (x/p) :=
          ⟨late,l,.inr (by unfold leN addN successor j;omega)⟩
        have g : j=x/p := (o.2 _ _ _ _ hd u co e).2
        unfold j at g
        omega
    refine ⟨x%p,u,?_⟩
    unfold eqN subN one successor
    rw [first] at e
    rw [show r-(half r-1+1)=j by unfold j;omega]
    exact e
  · rw [w,k] at e
    have g : f d (half r) = f 0 (half r) := middle_law _ _ _ a o odd d hd
    have co : Together r d j d (half r) := ⟨late,by unfold ltN; omega,.inl rfl⟩
    have bad : j = half r := (o.2 _ _ _ _ hd hd co (e.trans g.symm)).2
    unfold j at bad
    omega

private theorem reached (p : Nat) (g : Nat → Bool) :
    reach p g = true ↔ ∃ i, i<p ∧ g i=true := by
  induction p with
  | zero => simp [reach]
  | succ p ih =>
    rw [reach,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,b,c⟩|d)
      · exact ⟨i,by omega,c⟩
      · exact ⟨p,by omega,d⟩
    · rintro ⟨i,b,c⟩
      by_cases h : i=p
      · subst i
        exact .inr c
      · exact .inl ⟨i,by omega,c⟩

private theorem hit_iff (p r j : Nat) (f : Policy) : Hit p r f j=true ↔
    ∃ e, e<p ∧ f (j%p) (r-(j/p+1)) = f e (j/p) := by
  unfold Hit
  rw [reached]
  constructor
  · rintro ⟨i,b,h⟩
    exact ⟨i,b,of_decide_eq_true h⟩
  · rintro ⟨i,b,h⟩
    exact ⟨i,b,decide_eq_true h⟩

private theorem tally_top (n : Nat) (g : Nat → Bool) : tally n g ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [tally];split <;> omega

private theorem tally_low (n q : Nat) (g : Nat → Bool) (all : ∀i, i<n → q≤i → g i=true) :
    n-q≤tally n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tally]
    specialize ih (fun i hi => all i (by omega))
    by_cases h : q≤n
    · rw [all n (by omega) h];simp;omega
    · omega

private theorem tally_eq (n q : Nat) (g : Nat → Bool) (all : ∀ i, i<n → (g i=true ↔ q≤i)) :
    tally n g = n-q := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih (fun i hi => all i (by omega))]
    have w := all n (by omega)
    split
    · next h => have := w.mp h; omega
    · next h => have : ¬q≤n := fun u => h (w.mpr u); omega

theorem bounds_law : BoundsLaw := by
  intro p r f a o
  obtain ⟨hp,hh,_,_⟩ := ar a
  have pos : 0<p := by omega
  have step : (half r-1)*p+p = half r*p := by
    rw [← Nat.succ_mul,show (half r-1).succ = half r by omega]
  have h (j : Nat) (b : j < Size p r) (w : (half r-1)*p ≤ j) : Hit p r f j = true := by
    have high := (Nat.div_lt_iff_lt_mul pos).mpr (show j < half r*p from b)
    have low := (Nat.le_div_iff_mul_le pos).mpr w
    apply (hit_iff _ _ _ _).mpr
    rw [show j/p=half r-1 by omega]
    exact forced_law _ _ _ a o _ (Nat.mod_lt _ pos)
  have low := tally_low _ _ _ h
  have high := tally_top (Size p r) (Hit p r f)
  change (half r-1)*p+p = Size p r at step
  unfold leN Score both addN
  omega

private theorem pack_lt {p d i h : Nat} (a : i<h) (b : d<p) : Pack p i d < h*p := by
  have t := Nat.mul_le_mul_right p a
  rw [Nat.succ_mul] at t
  unfold Pack addN mulN
  omega

private theorem pack_inj {p d e i j : Nat} (a : d<p) (b : e<p)
    (w : Pack p i d = Pack p j e) : i=j ∧ d=e := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := pack_lt h a
    unfold Pack addN mulN at w this
    omega
  · subst j
    exact ⟨rfl,Nat.add_left_cancel w⟩
  · have := pack_lt h b
    unfold Pack addN mulN at w this
    omega

private theorem rotate {p d : Nat} (hp : 3≤p) (hd : d<p) :
    Next p d<p ∧ Next p (Next p d)<p ∧ Next p d≠d ∧ Next p (Next p d)≠d ∧
    Next p (Next p d) ≠ Next p d := by
  have step (x : Nat) : Next p x = if x+1=p then 0 else x+1 := by
    by_cases h : x+1=p <;> simp [Next,sameN,choose,zero,successor,h]
  obtain ⟨u,v⟩ := (rotate_law p d d (show 2≤p by omega) hd hd).1
  obtain ⟨w,z⟩ := (rotate_law p _ _ (show 2≤p by omega) u u).1
  refine ⟨u,w,v,?_,z⟩
  rw [step,step]
  split <;> split <;> omega

private theorem initial {p r q d i : Nat} (a : InRange p r) (lo : i<half r+spare r) :
    Layout p r q d i = Assign p r d i ∧
    ((i < half r ∧ Layout p r q d i = Pack p i d) ∨
      (i=half r ∧ spare r=1 ∧ Layout p r q d i = half r*p)) := by
  obtain ⟨hp,_,b,z⟩ := ar a
  have k : Layout p r q d i = Assign p r d i := by simp [Layout,choose,early,lo,addN]
  refine ⟨k,?_⟩
  rw [k]
  by_cases t : i<half r
  · exact .inl ⟨t,by simp [Assign,Mirror,sameN,early,choose,one,t,show p ≠ 1 by omega]⟩
  · exact .inr ⟨by omega,by omega,by
      simp [Assign,Mirror,sameN,early,choose,one,t,lo,addN,mulN,show p ≠ 1 by omega]⟩

private theorem initial_eq {p r q d i : Nat} (a : InRange p r) (lo : i<half r) :
    Layout p r q d i = Pack p i d := by
  rcases (initial (q:=q) (d:=d) a (show i<half r+spare r by omega)).2 with h|h
  · exact h.2
  · exact (Nat.ne_of_lt lo h.1).elim

private theorem later {p r q d i : Nat} (lo : half r+spare r ≤ i) :
    Layout p r q d i = Late p q d (r-(i+1)) := by
  simp [Layout,choose,early,show ¬i<half r+spare r by omega,addN,subN,successor]

private theorem packed_late {p r q d i : Nat} (a : InRange p r) (budget : q ≤ Slack p r)
    (hd : d<p) (hi : i<r) (lo : half r+spare r ≤ i) :
    ∃ t e, t<half r ∧ r-(i+1)≤t ∧ e<p ∧ e≠d ∧ Layout p r q d i=Pack p t e := by
  obtain ⟨hp,hh,_,z⟩ := ar a
  obtain ⟨u,v,w,x,_⟩ := rotate hp hd
  rw [later lo]
  by_cases h : Pack p (r-(i+1)) d < q
  · have t : r-(i+1)+1 < half r := by
      have bound : (half r-1)*p+p = half r*p := by
        rw [←Nat.succ_mul,show (half r-1).succ = half r by omega]
      unfold Slack Size mulN subN at budget
      unfold Pack addN mulN at h
      by_cases b : half r-1 ≤ r-(i+1)
      · have := Nat.mul_le_mul_right p b
        omega
      · omega
    exact ⟨_,_,t,Nat.le_succ _,v,x,by simp [Late,choose,early,h,successor]⟩
  · exact ⟨r-(i+1),_,by omega,Nat.le_refl _,u,w,by simp [Late,choose,early,h]⟩

private theorem late_inj {p q d i j : Nat} (hp : 3≤p) (hd : d<p)
    (e : Late p q d i=Late p q d j) : i=j := by
  obtain ⟨u,v,_,_,ne⟩ := rotate hp hd
  by_cases x : Pack p i d<q <;> by_cases y : Pack p j d<q <;>
    simp [Late,choose,early,successor,x,y] at e
  · exact Nat.succ.inj (pack_inj v v e).1
  · exact (ne (pack_inj v u e).2).elim
  · exact (ne (pack_inj u v e).2.symm).elim
  · exact (pack_inj u u e).1

private theorem no_mixed {p r q d i e j : Nat} (a : InRange p r) (budget : q≤Slack p r)
    (hd : d<p) (he : e<p) (hi : i<r)
    (u : half r+spare r≤i) (v : j<half r+spare r)
    (legal : d=e ∨ i+1+(j+1)≤r)
    (eq : Layout p r q d i = Layout p r q e j) : False := by
  obtain ⟨t,z,tb,lb,zb,ne,code⟩ := packed_late a budget hd hi u
  rw [code] at eq
  rcases (initial (q:=q) (d:=e) a v).2 with ⟨_,w⟩|⟨_,_,w⟩ <;> rw [w] at eq
  · have := pack_inj zb he eq
    omega
  · have := pack_lt tb zb
    omega

theorem layout_law : LayoutLaw := by
  intro p r q a budget
  obtain ⟨hp,_,_,z⟩ := ar a
  constructor
  · intro d i hd hi
    by_cases t : i<half r+spare r
    · rw [(initial a t).1]
      exact range_law _ _ _ _ hd hi
    · obtain ⟨k,e,kb,_,eb,_,eq⟩ := packed_late a budget hd hi (Nat.le_of_not_gt t)
      rw [eq,cost a]
      exact Nat.lt_of_lt_of_le (pack_lt kb eb) (Nat.le_add_right _ _)
  · intro d i e j hd he h eq
    obtain ⟨hi,hj,c⟩ := h
    unfold either eqN leN successor addN at c
    unfold eqN at eq
    unfold ltN at hi hj
    by_cases x : i<half r+spare r <;> by_cases y : j<half r+spare r
    · rw [(initial a x).1,(initial a y).1] at eq
      exact sound_law p r d i e j hd he ⟨hi,hj,c⟩ eq
    · exact (no_mixed a budget he hd hj (Nat.le_of_not_gt y) x (by omega) eq.symm).elim
    · exact (no_mixed a budget hd he hi (Nat.le_of_not_gt x) y c eq).elim
    · have w : d=e := by omega
      subst e
      rw [later (Nat.le_of_not_gt x),later (Nat.le_of_not_gt y)] at eq
      have := late_inj hp hd eq
      exact ⟨rfl,by unfold eqN;omega⟩

theorem tail_law : TailLaw := by
  intro p r q a _ j jbound
  obtain ⟨hp,hh,_,z⟩ := ar a
  have pos : 0<p := by omega
  have s := (Nat.div_lt_iff_lt_mul pos).mpr (show j < half r*p from jbound)
  have u := Nat.mod_lt j pos
  have rot := rotate hp u
  have k : Pack p (j/p) (j%p) = j := by
    unfold Pack mulN addN
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have lo : half r+spare r ≤ r-(j/p+1) := by omega
  have w : r-(r-(j/p+1)+1)=j/p := by
    have := Nat.zero_le (j/p)
    omega
  unfold iffP eqB lit leN
  rw [hit_iff]
  constructor
  · rintro ⟨e,b,h⟩
    rw [later lo,w,initial_eq a s] at h
    by_cases sub : j<q
    · simp [Late,choose,early,k,sub,successor] at h
      have bad := (pack_inj rot.2.1 b h).1
      omega
    · omega
  · intro h
    refine ⟨_,rot.1,?_⟩
    rw [later lo,w,initial_eq a s]
    simp [Late,choose,early,k,show ¬j<q by omega]

theorem exact_law : ExactLaw := by
  intro p r s a
  constructor
  · rintro ⟨f,optimal,e⟩
    unfold eqN at e
    subst s
    exact bounds_law p r f a optimal
  · rintro ⟨lo,hi⟩
    unfold leN addN at lo hi
    let q := Middle p r + Size p r - s
    have lim : q≤Slack p r := by unfold q Slack subN;omega
    refine ⟨_,layout_law p r q a lim,?_⟩
    have result := tally_eq (Size p r) q (Hit p r (Layout p r q))
      (fun j b => tail_law p r q a lim j b)
    unfold eqN Score addN
    rw [result]
    unfold q
    omega

theorem desk_law : DeskLaw := by
  intro s
  exact exact_law _ _ _ ⟨show 3≤4 by decide,show 2≤9 by decide⟩

theorem headroom_law : HeadroomLaw := by
  refine ⟨rfl,?_⟩
  intro r
  refine Iff.trans (Isolated.exact_law _ _ _) ?_
  change max r (r/2 * 4 + r%2) ≤ 32 ↔ r ≤ 16
  omega

end FirstExtra
