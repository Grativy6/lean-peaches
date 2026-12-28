import TightInterval
open Stripes.Tight Stripes.Density
noncomputable section
set_option maxHeartbeats 1400000

namespace DoubleEnd

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def minusN (a b : Nat) := a-b
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def beforeN (a : Nat) := a-1
def smaller (a b : Nat) := min a b
def larger (a b : Nat) := max a b
def power (e : Nat) := (2:Nat)^e
def isOdd (t : Nat) := Odd t
def oldWidth := Stripes.Stride.reach
def levelOf := Nat.log2

def Amount : Nat → Nat → Nat :=
fun m r => larger (minusN m (timesN 3 (plusN r 3)))
  (smaller (minusN m (timesN 3 (plusN r 2))) (minusN (power (nextN r)) (nextN m)))

def Limit : Nat → Nat :=
fun m => Amount m (levelOf m)

def Base : Nat → Nat → Nat :=
fun m t => timesN (power m) t

def Allowed : Nat → Prop :=
fun n => someN (fun w => someN (fun e => someN (fun g => someN (fun u =>
  both (leN 91 w) (both (fits w e g)
    (both (leN u (power e)) (eqN n (Base w u))))))))

def InteriorLaw : Prop :=
allN (fun m => allN (fun e => allN (fun g => allN (fun t =>
  implies (fits m e g) (implies (ltN t (power e)) (twin (Base m t)))))))

def WidthLaw : Prop :=
allN (fun m => allN (fun e => implies (leN 91 m)
  (iffP (someN (fun g => fits m e g)) (leN e (Limit m)))))

def GainLaw : Prop :=
allN (fun m => implies (leN 91 m)
  (both (leN (nextN (oldWidth m)) (Limit m)) (leN (Limit m) (plusN (oldWidth m) 4))))

def TurnLaw : Prop :=
allN (fun r => implies (leN 7 r)
  (both (eqN (Limit (power r)) (plusN (oldWidth (power r)) 4))
        (eqN (Limit (power r)) (nextN (Limit (beforeN (power r)))))))

def OriginalLaw : Prop :=
allN (fun m => allN (fun t => implies (leN 91 m)
  (implies (leN t (power (oldWidth m))) (twin (Base m t)))))

def WiderLaw : Prop :=
allN (fun m => allN (fun t => implies (leN 91 m)
  (implies (leN t (power (Limit m))) (twin (Base m t)))))

def OddLaw : Prop :=
allN (fun m => allN (fun t => implies (leN 91 m) (implies (isOdd t)
  (iffP (Allowed (Base m t)) (leN t (power (Limit m)))))))

def PrefixLaw : Prop :=
allN (fun m => allN (fun q => implies (leN 91 m)
  (iffP (allN (fun t => implies (leN t q) (Allowed (Base m t))))
        (leN q (power (Limit m))))))

def ApplyLaw : Prop :=
allN (fun n => implies (Allowed n) (twin n))

theorem interior_law : InteriorLaw := by
  intro m e g t plan top
  exact Stripes.Tight.interior plan top

theorem width_law : WidthLaw := by
  intro m e late
  change 91 ≤ m at late
  change (∃ g, fits m e g) ↔ e ≤ Limit m
  obtain ⟨_,height,low,cap,_⟩ := Stripes.Stride.all_widths late
  have bottom := Nat.log2_self_le (by omega : m ≠ 0)
  have top := Nat.lt_log2_self (n := m)
  have twice : (2:ℕ)^(m.log2+2) = 2^(m.log2+1)*2 := pow_succ 2 _
  unfold Limit Amount levelOf larger smaller nextN timesN plusN minusN power
  constructor
  · rintro ⟨g,_,_,_,cost,room⟩
    have ge : m.log2+1 < g := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [pow_succ]; omega
    by_cases h : g = m.log2+2
    · subst g; omega
    · omega
  · intro he
    by_cases a : e+3*(m.log2+3) ≤ m
    · exact ⟨m.log2+3,by omega,height,low,a,by omega⟩
    · refine ⟨m.log2+2,by omega,?_,by omega,by omega,by omega⟩
      rw [show m.log2+3+3=m.log2+2+3+1 by omega, tri_next] at height
      rw [show m.log2+2+3=m.log2+5 by omega]
      omega

theorem gain_law : GainLaw := by
  intro m late
  change 91 ≤ m at late
  obtain ⟨_,_,low,_,_⟩ := Stripes.Stride.all_widths late
  unfold both leN Limit Amount oldWidth Stripes.Stride.reach levelOf larger smaller
    nextN timesN plusN minusN power
  constructor <;> omega

theorem turn_law : TurnLaw := by
  intro r hr
  change 7 ≤ r at hr
  have grown : 2^7 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
  obtain ⟨_,_,low,_,_⟩ := Stripes.Stride.all_widths (by omega : 91 ≤ 2^r)
  rw [Nat.log2_two_pow] at low
  have prev : ((2:ℕ)^r-1).log2 = r-1 := by
    apply (Nat.log2_eq_iff (by omega : 2^r-1 ≠ 0)).mpr
    have eq := pow_succ (2:ℕ) (r-1)
    rw [show r-1+1=r by omega] at eq ⊢
    omega
  unfold both eqN Limit Amount oldWidth Stripes.Stride.reach levelOf larger smaller
    beforeN nextN timesN plusN minusN power
  rw [Nat.log2_two_pow,prev,show r-1+1=r by omega,pow_succ]
  constructor <;> omega

theorem original_law : OriginalLaw := by
  intro m t late h
  exact Stripes.Stride.both_full late h

theorem wider_law : WiderLaw := by
  intro m t late h
  change t ≤ 2^Limit m at h
  rcases eq_or_lt_of_le h with rfl | smaller
  · change twin (2^m * 2^Limit m)
    rw [← pow_add]
    have tail : 91 ≤ m + Limit m := by change 91 ≤ m at late; omega
    have endpoint : twin (2^(m+Limit m)*1) :=
      original_law (m+Limit m) 1 tail (Nat.two_pow_pos _)
    rwa [Nat.mul_one] at endpoint
  · obtain ⟨g,plan⟩ := (width_law m (Limit m) late).mpr (Nat.le_refl _)
    exact interior_law m _ g t plan smaller

private theorem holds {m t : ℕ} (late : 91 ≤ m) (lt : t ≤ 2^Limit m) :
    Allowed (Base m t) := by
  obtain ⟨g,plan⟩ := (width_law m (Limit m) late).mpr (Nat.le_refl _)
  exact ⟨m,Limit m,g,t,late,plan,lt,rfl⟩

theorem odd_law : OddLaw := by
  intro m t late oddT
  change Odd t at oddT
  change Allowed (Base m t) ↔ t ≤ 2^Limit m
  refine ⟨?_,holds late⟩
  rintro ⟨w,e,g,u,_,plan,stop,eq⟩
  change 2^m*t = 2^w*u at eq
  change u ≤ 2^e at stop
  have earlier : w ≤ m := by
    by_contra h
    have c : w = m+((w-m-1)+1) := by omega
    rw [c,pow_add,pow_succ (2:ℕ) (w-m-1),mul_assoc] at eq
    have ident := Nat.mul_left_cancel (Nat.two_pow_pos m) eq
    have evenT : t = 2 * (2^(w-m-1)*u) := by rw [ident]; ring
    obtain ⟨v,hv⟩ := oddT
    omega
  have z : 2^m*t ≤ 2^(w+e) := by
    rw [eq,pow_add]
    exact Nat.mul_le_mul_left _ stop
  by_contra large
  have longer : m+Limit m < w+e := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) z
  obtain ⟨big,height,low,cost,room⟩ := plan
  have up : fits m (Limit m+1) g := ⟨big,by omega,by omega,by omega,by omega⟩
  have impossible : Limit m+1 ≤ Limit m :=
    (width_law m (Limit m+1) late).mp ⟨g,up⟩
  omega

theorem prefix_law : PrefixLaw := by
  intro m q late
  change (∀ t ≤ q, Allowed (Base m t)) ↔ q ≤ 2^Limit m
  refine ⟨?_,fun h t ht => holds late (ht.trans h)⟩
  intro all
  by_contra h
  have bigger : Odd (2^Limit m+1) := by
    have hpos := (gain_law m late).1
    change oldWidth m+1 ≤ Limit m at hpos
    refine ⟨2^(Limit m-1),?_⟩
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ Limit m)]
  have smaller : 2^Limit m+1 ≤ (2:ℕ)^Limit m :=
    (odd_law m _ late bigger).mp (all _ (by omega))
  omega

theorem apply_law : ApplyLaw := by
  rintro n ⟨w,e,g,u,late,plan,stop,eq⟩
  change n = Base w u at eq
  rw [eq]
  have le : e ≤ Limit w := (width_law w e late).mp ⟨g,plan⟩
  exact wider_law w u late (Nat.le_trans stop (Nat.pow_le_pow_right (by decide) le))

end DoubleEnd
