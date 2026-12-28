import Shell

namespace Sector
open Dial Fence Shell
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def ordinate (n a : Int) := (root (4*n-3*a*a)-a)/2
def valid (n a : Int) : Bool :=
  let b := ordinate n a
  decide (0≤b ∧ norm a b=n)
def upto (n : Int) := (List.range n.toNat).map fun (i : Nat) => ((i : Int)+1)
def rows (n : Int) := (upto (root n)).filter (valid n)
def points (n : Int) := 6*(rows n).length
def occupied (n : Int) := decide (points n>0)

theorem within : a∈upto n ↔ 0<a ∧ a≤n := by
  simp only [upto,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩;omega
  intro g;exact ⟨(a-1).toNat,by omega,by omega⟩
theorem bound (g : Rep n a b) : a*a≤n ∧ a≤root n := by
  obtain ⟨u,v,w⟩ := g
  have t := Int.mul_nonneg (Int.le_of_lt u) v
  have := Int.mul_nonneg v v;have := Int.mul_pos u u
  unfold norm at w
  have k := basic (show 0≤n by omega)
  have := ordered (show 0≤root n+1 by omega) (show a*a<(root n+1)*(root n+1) by omega)
  omega
theorem extract (g : Rep n a b) : ordinate n a=b := by
  have h := identity a b
  obtain ⟨u,v,r⟩ := g
  rw [r] at h
  unfold ordinate
  rw [show 4*n-3*a*a=(a+2*b)*(a+2*b) by omega,square (by omega)]
  omega
theorem occurs : a∈rows n ↔ ∃ b,Rep n a b := by
  rw [rows,List.mem_filter,within]
  constructor
  · rintro ⟨⟨u,_⟩,v⟩
    exact ⟨ordinate n a,u,of_decide_eq_true v⟩
  rintro ⟨b,g⟩
  exact ⟨⟨g.1,(bound g).2⟩,by simp [valid,extract g,g.2.1,g.2.2]⟩
theorem entry (g : a∈rows n) : Rep n a (ordinate n a) := by
  obtain ⟨b,h⟩ := occurs.mp g;rw [extract h];exact h
theorem once (n : Int) : (rows n).Nodup := by
  apply List.Nodup.sublist List.filter_sublist
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro i j d a;exact d (by omega)
theorem live_test (t : 0<n) : occupied n=true ↔ live n := by
  simp only [occupied,points,decide_eq_true_eq,gt_iff_lt]
  constructor
  · intro p
    have u : (rows n).length>0 := by omega
    have e := List.getElem_mem (l:=rows n) (n:=0) u
    obtain ⟨b,h⟩ := occurs.mp e
    exact ⟨_,b,h.2.2⟩
  intro p;obtain ⟨a,b,y⟩ := wedge t p
  have := List.length_pos_of_mem (occurs.mpr ⟨b,y⟩)
  omega

def aligns (n m : Int) : Bool :=
  (rows n).all fun a => (rows m).any fun c => a*ordinate m c == ordinate n a*c
def unscaled (n m : Int) := occupied n && aligns n m && aligns m n
theorem matches_pair : aligns n m=true ↔ covers n m := by
  simp only [aligns,List.all_eq_true,List.any_eq_true,beq_iff_eq]
  constructor
  · intro g a b r
    obtain ⟨c,t,y⟩ := g _ (occurs.mpr ⟨b,r⟩)
    rw [extract r] at y
    exact ⟨c,_,entry t,y⟩
  intro e a g
  obtain ⟨c,d,r,p⟩ := e _ _ (entry g)
  exact ⟨c,occurs.mpr ⟨d,r⟩,by rw [extract r];exact p⟩
theorem match_iff (t : 0<n) : unscaled n m=true ↔ profile n m := by
  simp only [unscaled,Bool.and_eq_true,live_test t,matches_pair,profile,and_assoc]
end Sector
