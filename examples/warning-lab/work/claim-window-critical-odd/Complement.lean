import LongLCM
namespace Window.Block

def pool (t : ℕ) := Nat.lcmUpto (limit t)/2^t
def radix (t : ℕ) := 2^separation t
def bottom (t : ℕ) := pool t % radix t
def upper (t : ℕ) := pool t / radix t

theorem scale_pool (t : ℕ) : 2^t*pool t=Nat.lcmUpto (limit t) := by
  unfold pool
  apply Nat.mul_div_cancel'
  apply Finset.dvd_lcm (s:=Finset.Icc 1 (limit t)) (f:=id) (b:=2^t)
  have h := limit_succ t
  rw [widthAt,pow_succ'] at h
  have := Nat.two_pow_pos t
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem pool_pos (t : ℕ) : 0<pool t := by
  have h := Nat.lcmUpto_pos (limit t)
  rw [←scale_pool] at h
  exact Nat.pos_of_mul_pos_left h

theorem pool_lt (t : ℕ) (lo : 5≤t) : pool t<radix t*radix t := by
  have e := long_band _ lo
  rw [←scale_pool,←mul_assoc,←pow_add,show 5*t+t=6*t by omega] at e
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(6*t))
  have := room_first (by omega : 2≤t)
  rwa [radix,←pow_add,←pow_add,separation,
    show 6*t+(limit t-3*t+(limit t-3*t))=2*limit t by omega,pow_mul (2:ℕ) 2 (limit t),show (2:ℕ)^2=4 by decide]

theorem upper_lt (t : ℕ) (lo : 5≤t) : upper t < radix t :=
  (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (pool_lt _ lo)

variable {t x : ℕ}

theorem Candidate.divides (h : Candidate t x) (odd : Odd x) : x∣pool t := by
  have w : widthAt t*x∣widthAt t*(2*pool t) := by
    rw [show widthAt t*(2*pool t)=4*Nat.lcmUpto (limit t) by
      rw [←scale_pool,widthAt,pow_succ'];ring]
    exact h.2.1
  exact (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left (width_pos t)).mp w)

theorem Candidate.tail (h : Candidate t x) (lo : 2≤t) (odd : Odd x) :
    ∃ w, Odd w ∧ x=1+radix t*w := by
  obtain ⟨w,q,e⟩ := depth_form (h.odd_price lo odd)
  refine ⟨w,q,?_⟩
  have := h.1
  unfold radix
  omega

def Follows (t x : ℕ) := x∣pool t ∧ ∃ w, Odd w ∧ x=1+radix t*w

theorem Candidate.follows (h : Candidate t x) (lo : 2≤t) (odd : Odd x) : Follows t x :=
  ⟨h.divides odd,h.tail lo odd⟩

theorem lower_bound (h : Follows t x) :
    0<pool t/x ∧ bottom t ≤ pool t/x ∧ pool t/x ≤ upper t := by
  obtain ⟨w,a,c⟩ := h.2
  have div := h.1
  have top := Nat.mul_div_cancel' div
  have m := Nat.le_mul_of_pos_right (radix t) a.pos
  have small : radix t≤x := by omega
  have pos : 0<pool t/x :=
    Nat.div_pos (Nat.le_of_dvd (pool_pos _) div) (by omega)
  have b : pool t = pool t/x+radix t*(w*(pool t/x)) := by
    calc
      _ = x*(pool t/x) := top.symm
      _ = _ := by rw [c];ring
  have rem : pool t%radix t=(pool t/x)%radix t :=
    Eq.trans (congrArg (fun z => z%radix t) b) (Nat.add_mul_mod_self_left _ _ _)
  exact ⟨pos,rem.trans_le (Nat.mod_le _ _),Nat.div_le_div_left small (Nat.two_pow_pos _)⟩

theorem recover (h : Follows t x) (lo : 5≤t) :
    bottom t=pool t/x ∧ 0<bottom t ∧ bottom t∣upper t ∧ Odd (upper t/bottom t) ∧
    x=1+radix t*(upper t/bottom t) := by
  obtain ⟨w,a,c⟩ := h.2
  obtain ⟨pos,_,up⟩ := lower_bound h
  have small := up.trans_lt (upper_lt _ lo)
  have sum : pool t/x + radix t*(w*(pool t/x))=pool t := by
    calc
      _ = x*(pool t/x) := by rw [c];ring
      _ = _ := Nat.mul_div_cancel' h.1
  have h₁ := (Nat.div_mod_unique (Nat.two_pow_pos (separation t))).mpr
    (show pool t/x+radix t*(w*(pool t/x))=pool t ∧ pool t/x<radix t from ⟨sum,small⟩)
  have rem : bottom t=pool t/x := h₁.2
  have whole : upper t=w*(pool t/x) := h₁.1
  rw [rem,whole,Nat.mul_div_cancel _ pos]
  exact ⟨rfl,pos,dvd_mul_left _ _,a,c⟩

end Window.Block
