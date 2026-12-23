import ScaleFloor
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k w a i j D x b u : ℕ}

/-- A known leading coefficient and a monotone sequence of whole counts. -/
structure Model (k : ℕ) (P : R[X]) (f : ℕ → ℕ) : Prop where
  mono : P.Monic
  deg : P.natDegree=k
  whole : ∀ n : ℕ, P.eval (n:R)=((k.factorial*f n:ℕ):R)
  rising : Monotone f

theorem genuine (k : ℕ) : Model k (reports k) (fun n => ways n k) :=
  ⟨(reports_monic k).1,(reports_monic k).2,reports_at k,fun _ _ h => ways_mono_runs k _ _ h⟩

theorem Model.level {P : R[X]} {f : ℕ → ℕ} (p : Model k P f)
    (fact : HasDepth k.factorial w) (n b : ℕ) :
    Passes P (b+w) n ↔ 2^b∣f n := by
  rw [Passes,p.whole,Nat.cast_mul,factorial_cancel fact,cast_dvd]

def productAt (s : Finset ℕ) (i a x : ℕ) :=
  ∏ j∈s.erase i, (x+a-j)

theorem product_cast (s : Finset ℕ) (i x : ℕ) (h : ∀ j∈s, j≤a) :
    (productAt s i a x:R)=(withoutNode s i).eval ((x+a:ℕ):R) := by
  rw [productAt,Nat.cast_prod,withoutNode,eval_prod]
  apply prod_congr rfl
  intro j hj
  rw [eval_sub,eval_X,eval_C,Nat.cast_sub ((h _ (mem_of_mem_erase hj)).trans (Nat.le_add_left _ _))]

def change (s : Finset ℕ) (i a b w x : ℕ) :=
  2^b*productAt s i a x / 2^w

def addCount (k : ℕ) (s : Finset ℕ) (i a b w x : ℕ) :=
  ways x k + change s i a b w x

def altered (k : ℕ) (s : Finset ℕ) (i a b u : ℕ) :=
  reports k + C ((u:R)*2^b) * ((withoutNode s i).comp (X+C (a:R)))

theorem change_recovers (base : Base (rootsAt s) w) (hi : i∈s) (cover : ∀ j∈s, j≤a)
    (sep : radius s i≤b+1) (enough : w≤rent s i+b) (x : ℕ) :
    2^w * change s i a b w x = 2^b * productAt s i a x := by
  apply Nat.mul_div_cancel'
  rw [←cast_dvd,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,product_cast _ _ _ cover]
  exact move_safe base hi b sep enough (x+a)

theorem change_pass (base : Base (rootsAt s) w) (hi : i∈s) (cover : ∀ j∈s, j≤a)
    (sep : radius s i≤b+1) (enough : w≤rent s i+b) (x t : ℕ) :
    2^t ∣ change s i a b w x ↔
    (2:R)^(w+t) ∣ 2^b*(withoutNode s i).eval ((x+a:ℕ):R) := by
  have e := change_recovers base hi cover sep enough x
  have c := congrArg (fun n : ℕ => (n:R)) e
  push_cast at c
  rw [product_cast s i x cover] at c
  rw [←c,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ two_ne),cast_dvd]

theorem altered_ok (base : Base (rootsAt s) w) (hi : i∈s) (cover : ∀ j∈s, j≤a)
    (sep : radius s i≤b+1) (enough : w≤rent s i+b) (card : s.card=k)
    (form : k.factorial=2^w*u) :
    Model k (altered k s i a b u) (addCount k s i a b w) := by
  have lt : (C ((u:R)*2^b) * ((withoutNode s i).comp (X+C (a:R)))).natDegree <
      (reports k).natDegree := by
    apply (natDegree_C_mul_le _ _).trans_lt
    rw [natDegree_comp,natDegree_X_add_C,mul_one,withoutNode,
       natDegree_finsetProd_X_sub_C_eq_card,card_erase_of_mem hi,card,(reports_monic k).2]
    have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    omega
  refine ⟨(reports_monic k).1.add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans (reports_monic k).2,?_,?_⟩
  · intro n
    have eq : k.factorial*change s i a b w n=u*(2^b*productAt s i a n) := by
      rw [form,mul_comm _ u,mul_assoc,change_recovers base hi cover sep enough]
    rw [altered,eval_add,reports_at,eval_mul,eval_C,eval_comp,eval_add,eval_C,eval_X,
        addCount,mul_add,eq,Nat.cast_add (k.factorial * _),Nat.cast_mul u,Nat.cast_mul (2^b),
        Nat.cast_pow,Nat.cast_ofNat,product_cast s i n cover,Nat.cast_add,mul_assoc]
  · intro x y xy
    unfold addCount change
    exact Nat.add_le_add (ways_mono_runs _ _ _ xy)
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ (prod_le_prod
        (fun j _ => Nat.sub_le_sub_right (Nat.add_le_add_right xy _) j))))

end Window.Addresses
