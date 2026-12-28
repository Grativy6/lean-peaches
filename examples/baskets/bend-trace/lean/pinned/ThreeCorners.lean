import Clearance
open SunflowerGaps OneBend BentTrial GentleTurn Clearance
namespace ThreeCorners
set_option maxHeartbeats 2500000

-- Coordinates P, Q, R are scaled by d. A signed offset is twice a displacement.
def AtOffset (d : Nat) (p z : Spot) (o : Int) :=
  2*(xx z-(d:Int)*xx p) = o ∧ 2*(yy z-(d:Int)*yy p) = o
def Holds (d e : Nat) (p q r : Spot) (u v : Int) :=
  0<d ∧ 899*d=1396*e ∧ Proper u v ∧
  InCell d e west p ∧ InCell d e northQ q ∧ InCell d e east r ∧
  Dot u v p = Dot u v q ∧ Dot u v p = Dot u v r


private theorem bound_proj {u v h r : Zed} {p : Spot} (inLine : yes (LineMask u v h r p)) :
    (-r:Int) ≤ 2*(u*xx p+v*yy p)-h ∧ 2*(u*xx p+v*yy p)-h ≤ (r:Int) := by
  unfold yes LineMask smaller at inLine
  have le := of_decide_eq_true inLine
  unfold mag subZ double Dot addZ mulZ at le
  change ((u*xx p+v*yy p+(u*xx p+v*yy p)-h).natAbs : Int) ≤ r at le
  have a := Int.le_natAbs (a:=u*xx p+v*yy p+(u*xx p+v*yy p)-h)
  have b := Int.le_natAbs (a:=-(u*xx p+v*yy p+(u*xx p+v*yy p)-h))
  rw [Int.natAbs_neg] at b
  grind


private theorem norm_scale (d : Nat) (u v : Zed) :
    Norm (mulZ (castZ d) u) (mulZ (castZ d) v) = (d:Int)*Norm u v := by
  unfold Norm addZ mag mulZ castZ
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natCast_mul,Int.natCast_mul]
  grind


private theorem tight {u v h t : Int}
    (w : yes (LineMask u v h t west)) (n : yes (LineMask u v h t northQ))
    (r : yes (LineMask u v h t east)) (eq : 899*Norm u v = 1396*t) :
    1133*u = 263*v := by
  have a := bound_proj w
  have b := bound_proj n
  have c := bound_proj r
  change -t ≤ 2*(u*(-510)+v*228)-h ∧ 2*(u*(-510)+v*228)-h ≤ t at a
  change -t ≤ 2*(u*131+v*80)-h ∧ 2*(u*131+v*80)-h ≤ t at b
  change -t ≤ 2*(u*623+v*(-35))-h ∧ 2*(u*623+v*(-35))-h ≤ t at c
  change 899*((u.natAbs:Int)+(v.natAbs:Int))=1396*t at eq
  omega

theorem slope (d e : Nat) (p q r : Spot) (u v : Int) (h : Holds d e p q r u v) :
    1133*u = 263*v := by
  obtain ⟨pos,eq,_,hp,hq,hr,pq,pr⟩ := h
  have m := projection_law d e p west p u v hp rfl
  have n := projection_law d e p northQ q u v hq pq.symm
  have k := projection_law d e p east r u v hr pr.symm
  have a : (899:Int)*d=1396*e := by omega
  have h1 : (899:Int)*Norm (mulZ (castZ d) u) (mulZ (castZ d) v) =
      1396*mulZ (castZ e) (Norm u v) := by
    rw [norm_scale]
    unfold mulZ castZ
    grind
  have z := tight m n k h1
  unfold mulZ castZ at z
  apply Int.eq_of_mul_eq_mul_left (a:=(d:Int)) (by omega)
  grind

private theorem equal_read (p q : Spot) (u v : Int) (g : Proper u v)
    (s : 1133*u = 263*v) (h : Dot u v p=Dot u v q) :
    263*xx p+1133*yy p = 263*xx q+1133*yy q := by
  have nz : u≠0 := by
    intro zero
    have vv : v=0 := by omega
    exact g (by unfold eqZ Norm addZ mag zz;rw [zero,vv];rfl)
  unfold Dot addZ mulZ at h
  apply Int.eq_of_mul_eq_mul_left nz
  grind

private theorem box {d e : Nat} {p z : Spot} (h : InCell d e p z) :
    -(e:Int) ≤ 2*(xx z-(d:Int)*xx p) ∧ 2*(xx z-(d:Int)*xx p) ≤ e ∧
    -(e:Int) ≤ 2*(yy z-(d:Int)*yy p) ∧ 2*(yy z-(d:Int)*yy p) ≤ e := by
  obtain ⟨x,y⟩ := h
  change (((d:Int)*xx p-xx z+((d:Int)*xx p-xx z)).natAbs:Int) ≤ e at x
  change (((d:Int)*yy p-yy z+((d:Int)*yy p-yy z)).natAbs:Int) ≤ e at y
  omega

theorem corners (d e : Nat) (p q r : Spot) (u v : Int) (h : Holds d e p q r u v) :
    AtOffset d west p e ∧ AtOffset d northQ q (-(e:Int)) ∧ AtOffset d east r e := by
  have a := slope d e p q r u v h
  obtain ⟨_,price,proper,hp,hq,hr,pq,pr⟩ := h
  have s := equal_read _ _ _ _ proper a pq
  have t := equal_read _ _ _ _ proper a pr
  have bp := box hp
  have bq := box hq
  have br := box hr
  have eq : (899:Int)*d=1396*e := by omega
  simp only [AtOffset,west,east,northQ,xx,yy] at bp bq br s t ⊢
  grind

theorem witness :
    Holds 2792 1798 (-1423021,637475) (364853,222461) (1740315,-96821) 263 1133 := by
  unfold Holds Proper deny eqZ InCell both leZ
  decide

end ThreeCorners
