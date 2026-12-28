import Reserve
import OneDigit
noncomputable section
namespace Spare
open ClockAlgebra ClockRank Crossings OneDigit Reserve
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev Vec := Nat → K
def blend (x y : Vec) (a : K) : Vec := fun j => x j+a*y j
def mark (i : Nat) (w : Vec) := w i
def unitVec (i : Nat) : Vec := fun j => if i=j then 1 else 0
def ndax (w : Vec) := mkQ (w 0) (w 1) (w 2)
def nday (w : Vec) := mkQ (w 3) (w 4) (w 5)
def denv (w : Vec) := mkQ 0 (w 6) (w 7)
def cushion (w : Vec) := 1+abs (w 6)+abs (w 7)

def testX (t : K) (w : Vec) :=
  cross (ndax w) numX (denv w) t

def testY (t : K) (w : Vec) :=
  cross (nday w) numY (denv w) t

def vary (w : Vec) (p x : Q) :=
  mix (cushion w) (-1) p x

def newX (w : Vec) :=
  vary w numX (ndax w)

def newY (w : Vec) :=
  vary w numY (nday w)

def newD (w : Vec) :=
  vary w base (denv w)

theorem probes_law (t : K) : Linear blend (testX t) ∧ Linear blend (testY t) := by
  constructor <;> intro x y a <;>
    simp only [testX,testY,ndax,nday,denv,blend,cross,val,qa,qb,qc,mkQ] <;> ring

theorem linear_law (w : Vec) (p x : Q) (t : K) :
    val (vary w p x) t = cushion w*val p t+val x t := by
  unfold vary;rw [mix_law];ring

theorem unchanged_law (w : Vec) (t : K) :
    cross (newX w) numX (newD w) t=testX t w ∧
    cross (newY w) numY (newD w) t=testY t w := by
  unfold testX testY newX newY newD cross
  rw [linear_law,linear_law,linear_law]
  constructor <;> ring

theorem positive_law (w : Vec) : Legal (newD w) := by
  intro t a b
  have gt : 1 < val base t := by
    norm_num [val,base,mkQ,qa,qb,qc];nlinarith [sq_nonneg t]
  have h : 0 < cushion w := by unfold cushion;positivity
  have l : -abs (w 6) ≤ w 6*t := by
    have u := mul_le_mul_of_nonneg_right (neg_le_abs (w 6)) a
    nlinarith [abs_nonneg (w 6)]
  have g : -abs (w 7) ≤ w 7*t*t := by
    have p : t*t ≤ 1 := by nlinarith
    have u := mul_le_mul_of_nonneg_right (neg_le_abs (w 7)) (mul_nonneg a a)
    have v := mul_le_mul_of_nonneg_left p (abs_nonneg (w 7))
    linarith
  have t0 := mul_lt_mul_of_pos_left gt h
  unfold newD;rw [linear_law]
  simp only [denv,val,mkQ,qa,qb,qc,zero_add] at *
  unfold cushion at *
  linarith

theorem vanish_law (w : Vec) (id : Identical (newX w) (newY w) (newD w)) :
    ∀ i, i<8 → w i=0 := by
  have c : qa (newD w)=cushion w*qa base := by
    simp [newD,vary,denv,mix,mkQ,qa]
  have nn := (constant_law _ base_law).ne'
  have z (t : K) : val (ndax w) t=0 ∧ val (nday w) t=0 ∧ val (denv w) t=0 := by
    obtain ⟨h,g,k⟩ := id t
    rw [c] at h g k
    unfold newX at h;unfold newY at g;unfold newD at k
    rw [linear_law] at h g k
    exact ⟨(mul_eq_zero.mp (show qa base*val (ndax w) t=0 by linarith)).resolve_left nn,
      (mul_eq_zero.mp (show qa base*val (nday w) t=0 by linarith)).resolve_left nn,
      (mul_eq_zero.mp (show qa base*val (denv w) t=0 by linarith)).resolve_left nn⟩
  have a := z 0
  have b := z 1
  have d := z (-1)
  simp only [val,ndax,nday,denv,mkQ,qa,qb,qc] at a b d
  intro i hi
  have k : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> linarith only [a,b,d]

def Gets (m n : Nat) (x y : Nat → K) :=
  ∀ p q d : Q, Legal d → (∀ i, i<m → cross p numX d (x i)=0) →
    (∀ i, i<n → cross q numY d (y i)=0) → Identical p q d

theorem rigid_law (m n : Nat) (x y : Nat → K) (got : Gets m n x y) (w : Vec)
    (hx : ∀ i, i<m → testX (x i) w=0) (hy : ∀ i, i<n → testY (y i) w=0) :
    ∀ i, i<8 → w i=0 := by
  apply vanish_law
  refine got _ _ _ (positive_law w) ?_ ?_
  · intro i h;exact (unchanged_law _ _).1.trans (hx i h)
  · intro i h;exact (unchanged_law _ _).2.trans (hy i h)

theorem total_law (m n : Nat) (x y : Nat → K) (got : Gets m n x y) :
    8 ≤ m+n := by
  let tests := ((List.range m).map (fun i => testX (x i))) ++
    ((List.range n).map (fun i => testY (y i)))
  have valid : ∀ f ∈ tests, Linear blend f := by
    intro f h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h;exact (probes_law _).1
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h;exact (probes_law _).2
  have dual : Dual mark (List.range 8) unitVec := by
    intro i _
    constructor
    · simp [mark,unitVec]
    · intro j _ h;simp [mark,unitVec,Ne.symm h]
  by_contra h
  have short : tests.length < (List.range 8).length := by simp [tests];omega
  obtain ⟨w,z,i,mem,one⟩ := free_law blend mark (by intro j u v a;rfl)
    _ List.nodup_range unitVec dual tests valid short
  have k := rigid_law m n x y got w
    (fun j hj => z _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))))
    (fun j hj => z _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))))
    i (List.mem_range.mp mem)
  unfold mark at one;linarith

def hidden (u v : K) (i : Nat) : Vec := fun j =>
  if j=i then u*v else if j=i+1 then -(u+v) else if j=i+2 then 1 else 0

theorem sides_law (m n : Nat) (x y : Nat → K) (got : Gets m n x y) : 3 ≤ m ∧ 3 ≤ n := by
  constructor
  · by_contra h
    let w := hidden (x 0) (x 1) 0
    have f : ∀ i, i<m → testX (x i) w=0 := by
      intro i hi
      have e : i=0 ∨ i=1 := by omega
      rcases e with rfl|rfl <;>
        norm_num [testX,cross,ndax,denv,val,mkQ,qa,qb,qc,w,hidden] <;> left <;> ring
    have g : ∀ i, i<n → testY (y i) w=0 := by
      intro i _;norm_num [testY,cross,nday,denv,val,mkQ,qa,qb,qc,w,hidden]
    have b := rigid_law _ _ _ _ got w f g 2 (by decide)
    norm_num [w,hidden] at b
  · by_contra h
    let w := hidden (y 0) (y 1) 3
    have f : ∀ i, i<m → testX (x i) w=0 := by
      intro i _;norm_num [testX,cross,ndax,denv,val,mkQ,qa,qb,qc,w,hidden]
    have g : ∀ i, i<n → testY (y i) w=0 := by
      intro i hi
      have e : i=0 ∨ i=1 := by omega
      rcases e with rfl|rfl <;>
        norm_num [testY,cross,nday,denv,val,mkQ,qa,qb,qc,w,hidden] <;> left <;> ring
    have b := rigid_law _ _ _ _ got w f g 5 (by decide)
    norm_num [w,hidden] at b
end Spare
