import SevenGate
namespace PivotBound
open SunflowerGaps OneBend BentTrial GentleTurn Clearance FiveCorners SevenGate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def xA0 : Zed := 641
def yA0 : Zed := 148
def xB0 : Zed := 396
def yB0 : Zed := 438

def Domain : Zed → Zed → Prop :=
fun d e => both (ltZ zz d) (both (leZ (mulZ minQ d) (mulZ normQ e)) (leZ e d))

def XA : Zed → Zed → Zed :=
fun d e => subZ (mulZ xA0 d) e

def YA : Zed → Zed → Zed :=
fun d e => addZ (mulZ yA0 d) e

def XB : Zed → Zed → Zed :=
fun d e => subZ (mulZ xB0 d) e

def YB : Zed → Zed → Zed :=
fun d e => addZ (mulZ yB0 d) e

def Rise : Zed → Zed → Zed :=
fun d e => addZ (mulZ (XA d e) (YB d e)) (mulZ (YA d e) (XB d e))

def Run : Zed → Zed → Zed :=
fun d e => subZ (mulZ (XA d e) (XB d e)) (mulZ (YA d e) (YB d e))

def InsideCurve : Zed → Zed → Spot → Spot → Spot → Prop :=
fun d e c a b => leZ (mulZ (Run d e) (mag (Area c a b))) (mulZ (Rise d e) (Product c a b))

def OnCurve : Zed → Zed → Spot → Spot → Spot → Prop :=
fun d e c a b => eqZ (mulZ (Run d e) (mag (Area c a b))) (mulZ (Rise d e) (Product c a b))

def ShapeLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (both (ltZ zz (Run d e)) (ltZ (mulZ nine (Run d e)) (mulZ five (Rise d e))))))

def WidthRangeLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (FieldFit d e c a b) (Domain (castZ d) (castZ e)))))))

def BoundLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (FieldFit d e c a b) (InsideCurve (castZ d) (castZ e) c a b))))))

def UniqueLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b => allM (fun m =>
  imp (Large d e c a b m) (imp (OnCurve (castZ d) (castZ e) c a b) (Rows m))))))))

theorem shape_law : ShapeLaw := by
  intro d e h
  change 0 < d ∧ 899*d ≤ 1396*e ∧ e ≤ d at h
  have dd := Int.mul_pos h.1 h.1
  have lo := Int.mul_le_mul_of_nonneg_left (show d ≤ 2*e by grind) (Int.le_of_lt h.1)
  have hi := Int.mul_le_mul_of_nonneg_left h.2.2 (Int.le_of_lt h.1)
  have hi2 := Int.mul_le_mul_of_nonneg_left h.2.2 (show 0 ≤ e by grind)
  unfold both ltZ zz five nine Rise Run XA YA XB YB xA0 yA0 xB0 yB0 mulZ subZ addZ
  grind

theorem width_range_law : WidthRangeLaw := by
  rintro d e c a b ⟨m,tr,many⟩
  have low := width_law d e ⟨m,⟨c,a,b,tr⟩,many⟩
  exact ⟨Int.ofNat_lt.mpr tr.1,low,Int.ofNat_le.mpr tr.2.1⟩

-- Bounding the ratio by comparing the two pairs of contacts.
private theorem rectangle (X Y Z W x y z w : Int)
    (px : 0<X) (py : 0<y) (pz : 0<Z) (pw : 0<w)
    (a : X≤x) (b : y≤Y) (c : Z≤z) (d : w≤W)
    (pos : 0<X*Z-Y*W) :
    0 < x*z-y*w ∧ 0 < x*w+y*z ∧
    (X*Z-Y*W)*(x*w+y*z) ≤ (X*W+Y*Z)*(x*z-y*w) := by
  have nx := Int.lt_of_lt_of_le px a
  have nz := Int.lt_of_lt_of_le pz c
  have ny := Int.lt_of_lt_of_le py b
  have nw := Int.lt_of_lt_of_le pw d
  have h1 := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt pz)
  have h2 := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt nx)
  have h3 := Int.mul_le_mul_of_nonneg_right d (Int.le_of_lt py)
  have h4 := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt nw)
  have xy : 0 ≤ Y*x-X*y := by
    have l := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt px)
    have r := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt ny)
    grind
  have zw : 0 ≤ W*z-Z*w := by
    have l := Int.mul_le_mul_of_nonneg_right d (Int.le_of_lt pz)
    have r := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt nw)
    grind
  refine ⟨by grind,Int.add_pos (Int.mul_pos nx pw) (Int.mul_pos py nz),?_⟩
  have p := Int.mul_nonneg xy (Int.le_of_lt (Int.add_pos (Int.mul_pos pz nz) (Int.mul_pos nw pw)))
  have q := Int.mul_nonneg zw (Int.le_of_lt (Int.add_pos (Int.mul_pos px nx) (Int.mul_pos ny py)))
  have eq : (X*W+Y*Z)*(x*z-y*w)-(X*Z-Y*W)*(x*w+y*z) =
      (Y*x-X*y)*(Z*z+W*w)+(W*z-Z*w)*(X*x+Y*y) := by grind
  exact Int.sub_nonneg.mp (eq.symm ▸ Int.add_nonneg p q)

private theorem transfer (a b g h x y z w N K : Int)
    (first : b*x= -(a*y)) (second : h*z=g*w)
    (p : 0<a*g+b*h) (p' : 0<x*z-y*w) (d : 0<x*w+y*z)
    (le : K*(x*w+y*z) ≤ N*(x*z-y*w)) :
    K*((a*h-b*g).natAbs:Int) ≤ N*(a*g+b*h) := by
  have eq : (a*h-b*g)*(x*z-y*w)=(a*g+b*h)*(x*w+y*z) := by
    have id : (a*h-b*g)*(x*z-y*w)-(a*g+b*h)*(x*w+y*z)=
        (a*x-b*y)*(h*z-g*w)-(g*z+h*w)*(b*x+a*y) := by grind
    rw [second,first,Int.sub_self,show -(a*y)+a*y=0 by grind,Int.mul_zero,Int.mul_zero] at id
    grind
  have pos : 0<a*h-b*g := by
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt p')
    rw [Int.zero_mul,eq]
    exact Int.mul_pos p d
  rw [Int.natAbs_of_nonneg (Int.le_of_lt pos)]
  apply Int.le_of_mul_le_mul_right _ p'
  calc
    _ = K*((a*h-b*g)*(x*z-y*w)) := by grind
    _ = (a*g+b*h)*(K*(x*w+y*z)) := by rw [eq,Int.mul_left_comm]
    _ ≤ (a*g+b*h)*(N*(x*z-y*w)) := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt p)
    _ = _ := by grind

private theorem box {d e : Nat} {p z : Spot} (h : InCell d e p z) :
    -(e:Int) ≤ 2*(xx z-(d:Int)*xx p) ∧ 2*(xx z-(d:Int)*xx p) ≤ e ∧
    -(e:Int) ≤ 2*(yy z-(d:Int)*yy p) ∧ 2*(yy z-(d:Int)*yy p) ≤ e := by
  obtain ⟨x,y⟩ := h
  change (((d:Int)*xx p-xx z+((d:Int)*xx p-xx z)).natAbs:Int) ≤ e at x
  change (((d:Int)*yy p-yy z+((d:Int)*yy p-yy z)).natAbs:Int) ≤ e at y
  omega



private theorem local_bound {d e : Nat} {c a b : Spot} (dom : Domain d e)
    (pattern : Pattern d e c a b) (pos : ltZ zz (Product c a b)) :
    InsideCurve d e c a b := by
  obtain ⟨q,start,_,finish⟩ := pattern
  obtain ⟨p,hp,ps⟩ := q west (by simp [member,west,quartet])
  obtain ⟨r,hr,rs⟩ := q northQ (by simp [member,northQ,quartet])
  obtain ⟨s,hs,ss⟩ := start
  obtain ⟨t,ht,ts⟩ := finish
  have first : Ydiff c a * (xx r-xx p) = -(Xdiff c a * (yy p-yy r)) := by
    have l := ps.1; have k := rs.1
    unfold OnLine eqZ Dot addZ mulZ negZ at l k
    grind
  have second : Ydiff c b * (xx t-xx s) = Xdiff c b * (yy t-yy s) := by
    have l := ss.1; have k := ts.1
    unfold OnLine eqZ Dot addZ mulZ negZ at l k
    grind
  have bp := box hp;have br := box hr;have bs := box hs; have bt := box ht
  simp only [west,northQ,startB,finishB,xx,yy] at bp br bs bt
  have h : (0:Int)<d ∧ 899*(d:Int)≤1396*(e:Int) ∧ (e:Int)≤d := dom
  have q1 : 0 < XA d e ∧ 0 < p.2-r.2 ∧ 0 < XB d e ∧ 0 < t.2-s.2 ∧
      XA d e ≤ r.1-p.1 ∧ p.2-r.2 ≤ YA d e ∧ XB d e ≤ t.1-s.1 ∧ t.2-s.2 ≤ YB d e := by
    unfold XA YA XB YB xA0 yA0 xB0 yB0 addZ subZ mulZ
    grind
  obtain ⟨u,v,j,k,f,g,i,l⟩ := q1
  obtain ⟨d1,d2,cmp⟩ := rectangle _ _ _ _ _ _ _ _ u v j k f g i l (shape_law _ _ dom).1
  exact transfer (Xdiff c a) (Ydiff c a) (Xdiff c b) (Ydiff c b) _ _ _ _ _ _
    first second pos d1 d2 cmp

private theorem below_gate {N K P D : Int} (pk : 0<K) (pr : 9*K<5*N)
    (pp : 0<P) (sm : ¬ 9*P≤5*D) : K*D<N*P := by
  have l := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge sm) pk
  have r := Int.mul_lt_mul_of_pos_right pr pp
  grind

theorem bound_law : BoundLaw := by
  intro d e c a b fit
  have dom := width_range_law _ _ _ _ _ fit
  have pos := positive_law _ _ _ _ _ fit
  by_cases h : NearTurn c a b
  · rcases orientation_law _ _ _ _ _ fit h with r|r
    · exact local_bound dom r pos
    · have prod : Product c b a = Product c a b := by unfold Product addZ mulZ;grind
      have det : Area c b a = -Area c a b := by unfold Area subZ mulZ; grind
      have le := local_bound dom r (by rw [prod];exact pos)
      unfold InsideCurve mag at le
      rw [prod,det,Int.natAbs_neg] at le
      exact le
  · obtain ⟨pk,pr⟩ := shape_law _ _ dom
    exact Int.le_of_lt (below_gate (K:=Run d e) (N:=Rise d e) (P:=Product c a b)
      (D:=mag (Area c a b)) pk pr pos h)

theorem unique_law : UniqueLaw := by
  intro d e c a b m h eq
  have fit : FieldFit d e c a b := ⟨m,h⟩
  obtain ⟨pk,pr⟩ := shape_law _ _ (width_range_law _ _ _ _ _ fit)
  by_cases good : NearTurn c a b
  · exact roster_law _ _ _ _ _ _ h good
  have bad := below_gate (K:=Run d e) (N:=Rise d e) (P:=Product c a b)
    (D:=mag (Area c a b)) pk pr (positive_law _ _ _ _ _ fit) good
  exact False.elim (Int.ne_of_lt bad eq)

end PivotBound
