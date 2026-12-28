import ArrowRadicals

noncomputable section
namespace Marked
open Twelve

def Frame (A B : Space) := horizontal A ∧ horizontal B ∧ norm A=left u ∧
    norm B=left v ∧ norm (-A-B)=left w

theorem lengths :
    left u=144+126*Real.sqrt 5-54*Real.sqrt 2+54*Real.sqrt 5*Real.sqrt 2 ∧
    left v=168+72*Real.sqrt 2+24*Real.sqrt 5*Real.sqrt 2 ∧
    left w=312+54*Real.sqrt 5+18*Real.sqrt 2+6*Real.sqrt 5*Real.sqrt 2 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have g : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  norm_num [left,target,ev,u,v,w]
  refine ⟨?_,?_,?_⟩
  · linear_combination -27*h-27*g
  · linear_combination -12*h-12*g
  · linear_combination -3*h-3*g

def signature (i j : ℤ) : Q :=
  (144*i^2+168*j^2,126*i^2-72*i*j,-54*i^2+72*j^2,6*(3*i-2*j)^2)

theorem gram {A B : Space} (F : Frame A B) (i j : ℤ) :
    norm ((i:ℝ) • A + (j:ℝ) • B) = value (signature i j) := by
  obtain ⟨_,_,a,b,c⟩ := F
  obtain ⟨U,V,W⟩ := lengths
  rw [U] at a
  rw [V] at b
  rw [W] at c
  simp [signature,value,norm] at a b c ⊢
  linear_combination ((i:ℝ)^2-i*j)*a + ((j:ℝ)^2-i*j)*b + (i:ℝ)*j*c

theorem scalar (a : C) (H : ev a=0) : a=(0,0,0) := by
  rcases a with ⟨x,y,z⟩
  obtain ⟨rfl,rfl,rfl,_⟩ := FourNumbers.free x y z 0 (by simpa [FourNumbers.v,ev] using H)
  rfl

theorem constant {t : V} (h : t.1.2.2=t.2.1.2.2 ∧ t.1.2.2=t.2.2.2.2)
    (H : horizontal (geom t)) : (mag t).2.2.1=0 ∧ (mag t).2.2.2=0 := by
  have E := scalar (plus t.1 (plus t.2.1 t.2.2)) (by
    rw [reads_add,reads_add,←add_assoc];exact H)
  have E0 := congrArg (fun x : C => x.2.2) E
  simp only [plus] at E0
  have a : t.1.2.2=0 := by omega
  simp [mag,square,addQ,←h.1,←h.2,a]

theorem rigid {A B : Space} (F : Frame A B) {t : V} {i j : ℤ}
    (common : t.1.2.2=t.2.1.2.2 ∧ t.1.2.2=t.2.2.2.2)
    (vanish : geom t+((i:ℝ) • A+(j:ℝ) • B)=0) :
    t=diag z ∧ i=0 ∧ j=0 := by
  have H : horizontal (geom t) := by
    have h := F.1
    have g := F.2.1
    have X := congrArg Prod.fst vanish
    have Y := congrArg (fun a : Space => a.2.1) vanish
    have Z := congrArg (fun a : Space => a.2.2) vanish
    simp [horizontal] at h g X Y Z ⊢
    linear_combination X + Y + Z - (i:ℝ)*h - (j:ℝ)*g
  obtain ⟨C0,D⟩ := constant common H
  have same : value (mag t)=value (signature i j) := by
    rw [←reads_norm,←gram F,eq_neg_of_add_eq_zero_left vanish]
    simp [norm];ring
  let a := mag t
  let b := signature i j
  have E : FourNumbers.v (a.1-b.1) (a.2.1-b.2.1) (a.2.2.1-b.2.2.1) (a.2.2.2-b.2.2.2)=0 := by
    change value a=value b at same
    simp only [FourNumbers.v,Int.cast_sub]
    unfold value at same
    linear_combination same
  obtain ⟨_,_,c,d⟩ := FourNumbers.free _ _ _ _ E
  simp only [a,b,signature,C0,D] at c d
  have p : 3*i-2*j=0 := by nlinarith [sq_nonneg (3*i-2*j)]
  have h : i=0 := by
    have e : 3*i = 2*j := by omega
    have u := congrArg (fun n : ℤ => n^2) e
    nlinarith
  have l : j=0 := by omega
  have zero : geom t=0 := by simpa [h,l] using vanish
  have x := scalar t.1 (congrArg Prod.fst zero)
  have y := scalar t.2.1 (congrArg (fun u : Space => u.2.1) zero)
  have z0 := scalar t.2.2 (congrArg (fun u : Space => u.2.2) zero)
  exact ⟨Prod.ext x (Prod.ext y z0),h,l⟩

end Marked
