import FirstLoss
 /- Eight new losses can occupy only four positions per shorter period.
   Carry the remainder into the next calculation. If this remainder
   is long, the part still missing lies in one shorter period. -/
noncomputable section
namespace Fragments
open Stripes Stripes.Deep Stripes.Share Stripes.Continue Finset
open scoped Classical
variable {S : Finset ℕ} {e x a n p d t i k m y : ℕ}

theorem subset_part (S : Finset ℕ) (a : ℕ) (h : i≤n) :
    (part S a i).card ≤ (part S a n).card :=
  card_le_card (filter_subset_filter _ (range_mono h))

def remCost (n e : ℕ) := 2^(83-e)*(n%2^e)

def Credit (S : Finset ℕ) (e b : ℕ) :=
  ∀ a n, 3*(n*S.card)+8*remCost n e ≤ P*(3*(part S a n).card+b)

theorem reserve {v : ℕ} (Y : Price S v) (H : e≤83) : Credit S e (3*v+8) := by
  intro a n
  have h : remCost n e ≤ P := by
    calc
      _ ≤ 2^(83-e)*2^e := Nat.mul_le_mul_left _ (Nat.mod_lt n (Nat.two_pow_pos e)).le
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel H]
  nlinarith only [Y a n,h]

theorem charge {v : ℕ} (Y : Credit S e v) : Price S ((v+2)/3) := by
  intro a n
  have h := Y a n
  have u : v ≤ 3*((v+2)/3) := by omega
  nlinarith only [h,Nat.mul_le_mul_left P u,Nat.zero_le (remCost n e)]

/-- A layer of eight new losses repeats every 4D. At most four can
    appear in any D consecutive positions. Keep the signed remainder
    from the previous D instead of rounding it up at each layer. -/
theorem four_parts {D v : ℕ} (pos : 0<D) (n : ℕ)
    (main : n/(4*D)*8 ≤ v)
    (last : 3*D ≤ n%(4*D) → (n/(4*D)+1)*8 ≤ v+4) :
    3*(n*8)+8*(n%(4*D)) ≤ 4*D*(3*v+16)+8*(4*(n%D)) := by
  let r := n%(4*D)
  have E : r%D=n%D := Nat.mod_mod_of_dvd n (dvd_mul_left D 4)
  have upper : r<4*D := Nat.mod_lt _ (by omega)
  have less (q : ℕ) (L : r<q*D) : r/D<q := (Nat.div_lt_iff_lt_mul pos).mpr L
  have margin := Nat.div_add_mod r D
  rw [E] at margin
  have split : 4*D*(n/(4*D))+r=n := Nat.div_add_mod n (4*D)
  change 3*(n*8)+8*r ≤ 4*D*(3*v+16)+8*(4*(n%D))
  by_cases h : 3*D ≤ r
  · have R : r ≤ 3*D + n%D := by
      have := Nat.mul_le_mul_left D (show r/D≤3 by have := less 4 upper;omega)
      omega
    linarith only [split,R,Nat.mul_le_mul_left D (last h),pos]
  · have R : r ≤ 2*D + n%D := by
      have := Nat.mul_le_mul_left D (show r/D≤2 by have := less 3 (by omega);omega)
      omega
    linarith only [split,R,Nat.mul_le_mul_left D main]

theorem edge (A : Short S (e+2)) (B : Small S) (le : e+2≤83)
    (amount : S.card=2^(83-(e+2))*8)
    (few : ∀ a, (part S a (2^e)).card≤4) (a n : ℕ) :
    3*(n*S.card)+8*remCost n (e+2) ≤ P*(3*(part S a n).card+16)+8*remCost n e := by
  have V := volume A B le
  have L := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (V.symm.trans amount)
  have big (m : ℕ) : (part S a (4*2^e*m)).card=m*8 := by
    rw [show 4*2^e=2^(e+2) by rw [pow_add,mul_comm];rfl,repeat_count A,L]
  have base : n/(4*2^e)*8 ≤ (part S a n).card := by
    rw [←big]
    exact subset_part _ _ (Nat.mul_div_le _ _)
  have rest : 3*2^e ≤ n%(4*2^e) → (n/(4*2^e)+1)*8 ≤ (part S a n).card+4 := by
    intro Z
    let h := 4*2^e-n%(4*2^e)
    have cut : (part S (a+n) h).card ≤ 4 :=
      (subset_part _ _ (by unfold h;omega : h≤2^e)).trans (few _)
    have eq : n+h=4*2^e*(n/(4*2^e)+1) := by
      rw [mul_add,mul_one]
      have := Nat.div_add_mod n (4*2^e)
      have := Nat.mod_lt n (by positivity : 0<4*2^e)
      unfold h
      omega
    rw [←big,←eq,plus]
    omega
  have h := Nat.mul_le_mul_left (2^(83-(e+2))) (four_parts (Nat.two_pow_pos _) n base rest)
  have factor : P=2^(83-(e+2))*(4*2^e) := by
    rw [show 4*2^e=2^(e+2) by rw [pow_add,mul_comm];rfl,←pow_add,Nat.sub_add_cancel le]
  have ratio : 2^(83-e)=2^(83-(e+2))*4 := by
    rw [show 83-e=83-(e+2)+2 by omega,pow_add];rfl
  rw [amount,remCost,remCost,factor,ratio,show 2^(e+2)=4*2^e by rw [pow_add,mul_comm];rfl]
  linarith only [h]

theorem live_before (k a d m y t : ℕ)
    (H : watch k a d m y (t+1)=.lost) :
    watch k a d m y t=.pending ∨ watch k a d m y t=.lost := by
  induction t generalizing m y with
  | zero => exact .inl rfl
  | succ t ih =>
    rw [watch] at H ⊢
    dsimp only at H ⊢
    split at H <;> rename_i e
    · rw [ite_eq_left e]
      exact ih _ _ H
    rw [ite_eq_right e]
    split at H <;> rename_i f
    · rw [ite_eq_left f]
      exact ih _ _ H
    rw [ite_eq_right f]
    exact .inr H

def waitingList (x a d t : ℕ) :=
  ((range (4^t)).filter (fun i => watch (extend x d i) a d 1 1 t=.pending)).image (extend x d)

theorem waiting_size (x a d t : ℕ) :
    (waitingList x a d t).card≤count x a d 1 1 t .pending := by
  rw [count,show widthAt d 1=d by simp [widthAt]]
  exact card_image_le

theorem tag_new (tr : Transfer x a n p d) (low : x<2^d)
    (cap : baseOrder d p+3*(1+(t+1))<2^d)
    (h : k∈lost x a d (t+1) \ lost x a d t) :
    k%2^(d+2*t) ∈ waitingList x a d t := by
  obtain ⟨now,old⟩ := mem_sdiff.mp h
  obtain ⟨B,H⟩ := mem_filter.mp now
  have reach := reach_of_lt tr cap
  obtain ⟨C,W⟩ := words_spec tr low reach
  have matchK := (C.sound k H).1
  have before := live_before _ _ _ _ _ _ (W k H)
  let z := k%2^(d+2*t)
  have limit : z<2^(d+2*t) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have sm : z%2^d=x := by
    rw [←matchK]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have index : z/2^d<4^t := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),mul_comm]
    rwa [pow_add,pow_mul,show 2^2=4 by decide] at limit
  have eq : extend x d (z/2^d)=z := by rw [extend,Nat.mod_eq_of_lt low,←sm,Nat.mod_add_div]
  have live := initial tr z (by rw [show widthAt d 1=d by simp [widthAt],sm,Nat.mod_eq_of_lt low])
  have same := live.agree (reach.earlier (by omega : 1+t≤1+(t+1))) (k:=k) (by
    rw [show widthAt d (1+t)=d+2*t by unfold widthAt;omega,Nat.mod_eq_of_lt limit])
  rw [same] at before
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr index,?_⟩,eq⟩
  rw [eq]
  apply before.resolve_right
  intro L
  exact old (mem_filter.mpr ⟨B,mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr index,
    by rw [eq];exact L⟩,eq⟩⟩)

theorem pending_cap (tr : Transfer x a n p d) (low : x<2^d)
    (wide : d+2*(t+1)≤83) (cap : baseOrder d p+3*(1+(t+1))<2^d)
    (U : count x a d 1 1 t .pending≤4) (b : ℕ) :
    (part (lost x a d (t+1) \ lost x a d t) b (2^(d+2*t))).card≤4 := by
  apply le_trans _ ((waiting_size x a d t).trans U)
  apply card_le_card_of_injOn (fun i => (b+i)%2^(d+2*t))
  · intro i I
    have h := tag_new tr low cap (mem_filter.mp I).2
    rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : d+2*t≤83))] at h
  · intro i I j J E
    have A := mem_range.mp (mem_filter.mp I).1
    have B := mem_range.mp (mem_filter.mp J).1
    exact (Nat.ModEq.add_left_cancel' b E).eq_of_lt_of_lt A B

end Fragments


namespace Fragments
open Stripes Stripes.Deep Stripes.Share Stripes.Continue Finset

variable {x a n p d t v : ℕ}

open scoped Classical

theorem discounted_step (tr : Transfer x a n p d) (low : x<2^d)
    (wide : d+2*(t+1)≤83) (cap : baseOrder d p+3*(1+(t+1))<2^d)
    (old : Credit (lost x a d t) (d+2*t) v)
    (pending : count x a d 1 1 t .pending≤4)
    (more : count x a d 1 1 (t+1) .lost = 4*count x a d 1 1 t .lost+8) :
    Credit (lost x a d (t+1)) (d+2*(t+1)) (v+16) := by
  have head := depth_size tr low (by omega : d+2*t≤83) (by omega)
  have last := depth_size tr low wide cap
  have incl := early_subset tr low (by omega : baseOrder d p+3*(1+t)<2^d)
  have eq : d+2*t+2=d+2*(t+1) := by omega
  have X : Short (lost x a d (t+1) \ lost x a d t) (d+2*t+2) := by
    rw [eq]
    intro i j h
    simp only [seen,mem_sdiff]
    exact and_congr (sliced x a d _ wide i j h)
      (not_congr ((sliced x a d t (by omega)).more (by omega) i j h))
  have B : (lost x a d (t+1) \ lost x a d t).card=2^(83-(d+2*t+2))*8 := by
    rw [card_sdiff_of_subset incl,eq,head.2,last.2,more,
      show 83-(d+2*t)=83-(d+2*(t+1))+2 by omega,pow_add,mul_add,
      show 2^(83-(d+2*(t+1)))*(4*count x a d 1 1 t .lost) =
        2^(83-(d+2*(t+1)))*2^2*count x a d 1 1 t .lost by ring,Nat.add_sub_cancel_left]
  intro b m
  have Y := edge X (fun i h => last.1.small i (mem_sdiff.mp h).1)
    (by omega) B (pending_cap tr low wide cap pending) b m
  have Z := old b m
  rw [eq] at Y
  have split : (part (lost x a d (t+1)) b m).card =
      (part (lost x a d t) b m).card+(part (lost x a d (t+1) \ lost x a d t) b m).card := by
    have h : part (lost x a d t) b m ⊆ part (lost x a d (t+1)) b m :=
      fun _ H => mem_filter.mpr ⟨(mem_filter.mp H).1,incl (mem_filter.mp H).2⟩
    have H : part (lost x a d (t+1) \ lost x a d t) b m =
        part (lost x a d (t+1)) b m \ part (lost x a d t) b m := by
      ext i;rw [part,part,part,mem_sdiff,mem_filter,mem_filter,mem_filter]
      simp only [seen,mem_sdiff]
      constructor
      · exact fun ⟨I,H,N⟩ => ⟨⟨I,H⟩,fun X => N X.2⟩
      · exact fun ⟨⟨I,H⟩,N⟩ => ⟨I,H,fun X => N ⟨I,X⟩⟩
    rw [H,card_sdiff_of_subset h,Nat.add_sub_of_le (card_le_card h)]
  have E : (lost x a d (t+1)).card =
      (lost x a d t).card+(lost x a d (t+1) \ lost x a d t).card := by
    rw [card_sdiff_of_subset incl,Nat.add_sub_of_le (card_le_card incl)]
  rw [split,E,mul_add m]
  linarith only [Y,Z]

def Due (t : ℕ) := 26+(t-2)*16

theorem discounted (tr : Transfer x a n p d) (low : x<2^d)
    (wide : d+2*t≤83) (cap : baseOrder d p+3*(1+t)<2^d) (late : 2≤t)
    (rates : ∀ i,2 ≤ i → i ≤ t → count x a d 1 1 i .pending=4 ∧
        12*count x a d 1 1 i .lost+32=11*4^i) :
    Credit (lost x a d t) (d+2*t) (Due t) := by
  induction t,late using Nat.le_induction with
  | base =>
    have C := trails tr low wide cap le_rfl (q:=8) (fun i l h => (rates i l h).2) (.inr rfl)
    exact reserve C wide
  | succ t old ih =>
    have prev := ih (by omega) (by omega) (fun i l h => rates i l (by omega))
    rw [show Due (t+1)=Due t+16 by unfold Due;omega]
    obtain ⟨Q,H⟩ := rates t old (Nat.le_succ _)
    have L := (rates _ (by omega) le_rfl).2
    rw [pow_succ] at L
    exact discounted_step tr low wide cap prev Q.le (by omega)

end Fragments
