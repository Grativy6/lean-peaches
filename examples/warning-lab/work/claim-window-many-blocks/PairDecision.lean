import ProbeThree
noncomputable section
namespace Window.OddSurvey
open Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {t h e n a b k w v q m : ℕ} {xs : List ℕ}

theorem square_control (c : ℕ) (test : ∀ i : Fin 8, ¬8∣i.val^2+c) (n h : ℕ) :
    ¬2^(2*h+3)∣n^2+2^(2*h)*c := by
  induction h generalizing n with
  | zero =>
    intro hit
    apply test ⟨n%8,Nat.mod_lt _ (by decide)⟩
    have H : 8∣n^2+c := by simpa using hit
    have E : n%8≡n [MOD 8] := Nat.mod_mod _ _
    exact Nat.modEq_zero_iff_dvd.mp
      (((E.pow 2).add_right c).trans (Nat.modEq_zero_iff_dvd.mpr H))
  | succ h ih =>
    intro hit
    have D : 2∣n^2+2^(2*(h+1))*c :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1≤2*(h+1)+3)) hit
    have B : 2∣n^2 := (Nat.dvd_add_left
      (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 1≤2*(h+1))) c)).mp D
    obtain ⟨j,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow B
    rw [show 2*(h+1)+3=2+(2*h+3) by omega,show 2*(h+1)=2+2*h by omega,
      pow_add,pow_add (2:ℕ) 2 (2*h),mul_pow,mul_assoc,←mul_add] at hit
    exact ih j ((Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos 2)).mp hit)

def PairPack (k b v : ℕ) (xs : List ℕ) :=
  xs.length+2=k ∧ xs.Nodup ∧
    xs.all (fun i => decide (2≤ i ∧ Pass k b v i xs))=true
instance (k b v : ℕ) (xs : List ℕ) : Decidable (PairPack k b v xs) := by
  unfold PairPack;infer_instance

theorem PairPack.read (pack : PairPack k b v xs) (i : ℕ) (hi : i∈xs.toFinset) :
    2≤ i ∧ 2^b∣ways i k ∧ differences xs.toFinset i∣(2:R)^v := by
  have f : 2≤ i ∧ Pass k b v i xs := of_decide_eq_true
    ((List.all_eq_true.mp pack.2.2) i (List.mem_toFinset.mp hi))
  exact ⟨f.1,(clears_iff ..).mp f.2.1,
    dvd_trans (pay_price pack.2.1 i) (small_dvd _ _ f.2.2)⟩

theorem PairPack.cover (pack : PairPack k b v xs)
    (odd : Odd k) (depth : 2^w∣k.factorial) (eq : q+1+e+v=b+w)
    (measure : ∀ j : Fin 3, Reading xs k (e+1) h a m j.val)
    (room : e+1+1+h≤q+1+e) (none : ∀ y, ¬2^(e+1)∣model a m y)
    (hit : 2^b∣ways n k) : ∃ i∈xs, n≡i [MOD 2^(q+1)] := by
  have sz := pack.1
  have ol : Odd xs.length := by
    rw [Nat.odd_iff];have := Nat.odd_iff.mp odd;omega
  have pos : xs.toFinset.Nonempty := card_pos.mp
    (by rw [List.toFinset_card_of_nodup pack.2.1];exact ol.pos)
  have prices (i) (hi : i∈xs.toFinset) := (pack.read i hi).2.2
  have pay (i) (hi : i∈xs.toFinset) := scaled_value depth eq (pack.read i hi).2.1
  obtain ⟨Q,f,dq,split⟩ := error_split _ _ prices pay
    (by rw [(reports_monic _).2,List.toFinset_card_of_nodup pack.2.1,sz])
  by_contra! miss
  have far := if_far pos prices split (scaled_value depth eq hit) (fun i hi => miss i (List.mem_toFinset.mp hi))
  have H := probe_three (t:=e+1) dq a m (fun i l => reading_ok pack.2.1 ol
    (fun x hx => l.trans (pack.read x (List.mem_toFinset.mpr hx)).1)
    room split (measure ⟨i,by omega⟩)) n
  apply none n
  apply (cast_dvd _ _).mp
  simpa using dvd_sub far H

theorem PairPack.only (pack : PairPack k (2*k) v xs)
    (big : 5≤k) (odd : Odd k) (depth : 2^w∣k.factorial) (eq : q+1+e+v=2*k+w)
    (measure : ∀ j : Fin 3, Reading xs k (e+1) h a m j.val)
    (room : e+1+1+h≤q+1+e) (none : ∀ y, ¬2^(e+1)∣model a m y)
    (cap : Nat.lcmUpto k*2 ≤ 2^(q+1)) (alone : Alone xs (q+1) (Nat.lcmUpto k*2) (2*k+1))
    (n : ℕ) : Extra n k ↔ n=2*k+1 := by
  refine ⟨?_,fun l => l.symm ▸ halfway _⟩
  intro hit
  have small := uniform_bound big odd hit
  obtain ⟨i,hi,a⟩ := pack.cover odd depth eq measure room none (halfway_divides _ _ hit)
  have lo : n<2^(q+1) := by omega
  have z := (Nat.mod_eq_of_lt lo).symm.trans a
  have f : i%2^(q+1)<Nat.lcmUpto k*2 → i%2^(q+1)=2*k+1 :=
    of_decide_eq_true ((List.all_eq_true.mp alone) _ hi)
  exact z.trans (f (by omega))

end Window.OddSurvey
