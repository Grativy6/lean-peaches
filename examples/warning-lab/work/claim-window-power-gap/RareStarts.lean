import Sweep
noncomputable section
namespace Window.PowerGap
open Finset

open scoped Classical
variable {N d B T X Y q a x y V : ℕ}

structure Panel (N d B T X Y V : ℕ) : Prop where
  left : 0<X
  modPos : 0<d
  long : 1<B
  curve : B^3*N≤d*X^3
  minSlope : d*Y^2<B*N
  maxSlope : T*N≤V*(d*X^2)

theorem window (p : Panel N d B T X Y V) (hx : x∈Ico X Y)
    (h : Close B N (d*x^2) q a) (lt : q<T) : 1≤a ∧ a≤V := by
  obtain ⟨l,r⟩ := mem_Ico.mp hx
  have ep := p.left.trans_le l
  have ed := p.modPos
  have b := p.long
  constructor
  · by_contra! z
    have zero := h.below
    rw [show a=0 by omega,zero_mul,mul_zero,zero_add] at zero
    have lower := Nat.mul_le_mul_left B (Nat.le_mul_of_pos_left N h.positive)
    exact p.minSlope.not_ge (lower.trans
      (zero.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.le _))))
  by_contra! bad
  have lim := (Nat.mul_le_mul_right N lt.le).trans (p.maxSlope.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 2))))
  have more := Nat.mul_le_mul_right (d*x^2) bad
  rw [Nat.succ_mul] at more
  have c := Nat.mul_le_mul_left B ((Nat.add_le_add_right lim (d*x^2)).trans more)
  rw [mul_add] at c
  have hard := Nat.mul_lt_mul_of_pos_right b (by positivity : 0<d*x^2)
  rw [one_mul] at hard
  have := h.above
  omega

theorem squeeze (s : Close B N (d*x^2) q a) (t : Close B N (d*y^2) q a)
    (pd : 0<d) (pos : 0<B) (pa : 1≤a) (py : 0<y)
    (le : x≤y) (hy : y≤Y) : y≤x+2*Y/B := by
  have start : B*(a*(d*y^2)) ≤ B*(a*(d*x^2))+d*x^2+d*y^2 :=
    t.above.trans (Nat.add_le_add_right s.below _)
  have part : x^2+y*(y-x)≤y^2 := by
    have u := Nat.mul_le_mul_left x le
    rw [Nat.mul_sub,pow_two,pow_two,mul_comm y x]
    have := Nat.mul_le_mul_right y le
    omega
  have limb : B*(a*(d*(y*(y-x)))) ≤ d*x^2+d*y^2 := by
    have w := Nat.mul_le_mul_left B (Nat.mul_le_mul_left a (Nat.mul_le_mul_left d part))
    rw [mul_add,mul_add,mul_add] at w
    omega
  have pc : d*y*(B*(y-x)) ≤ d*y*(2*Y) := by
    calc
      _ = B*(d*(y*(y-x))) := by ring
      _ ≤ B*(a*(d*(y*(y-x)))) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ pa)
      _ ≤ _ := limb.trans ((Nat.add_le_add
          (Nat.mul_le_mul_left d (Nat.pow_le_pow_left le 2)) (le_refl _)).trans
        (by nlinarith [Nat.mul_le_mul_left (d*y) hy]))
  have bound := Nat.le_of_mul_le_mul_left pc (by positivity)
  have cost : y-x≤2*Y/B := (Nat.le_div_iff_mul_le pos).mpr (by rwa [mul_comm])
  omega

theorem per_slope (p : Panel N d B T X Y V) (pos : 1≤a) (q : ℕ) :
    ((Ico X Y).filter (fun j => Close B N (d*j^2) q a)).card≤2*Y/B+1 := by
  let s := (Ico X Y).filter fun j => Close B N (d*j^2) q a
  rcases s.eq_empty_or_nonempty with empty|ne
  · change s.card≤_
    rw [empty,card_empty];exact Nat.zero_le _
  obtain ⟨i,hi,low⟩ := exists_min_image s id ne
  have sub : s ⊆ Icc i (i+2*Y/B) := by
    intro j hj
    obtain ⟨fit,valid⟩ := mem_filter.mp hj
    have big := p.left.trans_le (mem_Ico.mp fit).1
    have order : i≤j := low _ hj
    exact mem_Icc.mpr ⟨order,squeeze (mem_filter.mp hi).2 valid p.modPos
      (lt_trans (by decide : 0<1) p.long) pos big order (mem_Ico.mp fit).2.le⟩
  apply le_trans (card_le_card sub)
  rw [Nat.card_Icc,add_assoc,Nat.add_sub_cancel_left]

theorem rare_count (p : Panel N d B T X Y V) :
    loss N d B T X Y ≤ T*V*(2*Y/B+1) := by
  let R := Icc 1 T ×ˢ Icc 1 V
  let hits (v : ℕ × ℕ) := (Ico X Y).filter fun j => Close B N (d*j^2) v.1 v.2
  have sub : (Ico X Y).filter (rare N d B T) ⊆ R.biUnion hits := by
    intro x hx
    obtain ⟨fit,q,a,e,lt⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨(q,a),mem_product.mpr ⟨mem_Icc.mpr
      ⟨e.positive,lt.le⟩,mem_Icc.mpr (window p fit e lt)⟩,mem_filter.mpr ⟨fit,e⟩⟩
  apply le_trans ((card_le_card sub).trans card_biUnion_le)
  have number : R.card=T*V := by simp [R]
  rw [←number,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro v hv
  exact per_slope p (mem_Icc.mp (mem_product.mp hv).2).1 _

end Window.PowerGap
