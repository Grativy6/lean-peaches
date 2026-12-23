import FullDepth

noncomputable section
namespace Window.Cover
open Finset Window.K Window.Warning Window.Warning.Lift

def rows (k b y : ℕ) :=
  (range (2^(k.log2+b))).filter fun n => ways n k % 2^b = y%2^b

theorem mem_rows {k b y n : ℕ} :
    n ∈ rows k b y ↔ n < 2^(k.log2+b) ∧ Slice k b y n := by
  rw [rows,mem_filter,mem_range,Slice,Nat.ModEq,eq_comm (a:=ways n k % _)]

theorem at_depth (k b y n : ℕ) (hk : 0 < k) :
    (k.log2+(b+1),n) ∈ deep k (b+1) y ↔
    n ∈ rows k (b+1) y ∧ response (2^k.log2) n k%2=1 := by
  constructor
  · intro h
    have ha := (mem_filter.mp h).1
    have first := (mem_book.mp ha).2
    exact ⟨mem_rows.mpr ⟨first.1,first.holds⟩,(deep_iff _ _ _ hk ha).mp h⟩
  · rintro ⟨hn,odd⟩
    obtain ⟨small,hs⟩ := mem_rows.mp hn
    obtain ⟨a,ha,fit⟩ := (atlas_exact _ _ _ hk n).mp hs
    have neg : ¬Forces (Slice k (b+1) y) (k.log2+b) n := by
      rw [last_digit k b y n hk hs,odd]
      decide
    have lt := lt_of_not_ge (mt (earned_iff (mem_book.mp ha).2 fit (k.log2+b)).mpr neg)
    have cap := (mem_book.mp ha).1
    have e : a.1 = k.log2+(b+1) := by omega
    unfold Fits at fit
    rw [e,Nat.mod_eq_of_lt small] at fit
    rw [fit,←e,Prod.mk.eta]
    exact mem_filter.mpr ⟨ha,e⟩

theorem deep_card (k b y : ℕ) (hk : 0 < k) :
    (deep k (b+1) y).card = (live k.log2 k).card := by
  let m := k.log2
  obtain ⟨lo,hi⟩ := Binary.top k hk
  have row {a : End} (h : a ∈ deep k (b+1) y) :
      a.2 ∈ rows k (b+1) y ∧ response (2^m) a.2 k%2=1 := by
    apply (at_depth _ _ _ _ hk).mp
    rw [←(mem_filter.mp h).2]
    exact h
  apply card_bij (fun a _ => a.2 % 2^m)
  · intro a ha
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
      (response_read _ _ _ hi).symm.trans (row ha).2⟩
  · intro a ha c hc same
    obtain ⟨⟨sa,fa⟩,odd⟩ := And.intro (mem_rows.mp (row ha).1) (row ha).2
    obtain ⟨sc,fc⟩ := mem_rows.mp (row hc).1
    have eh : column m k (a.2%2^m) (a.2/2^m) % 2^(b+1) =
        column m k (a.2%2^m) (c.2/2^m) % 2^(b+1) := by
      rw [column,Nat.mod_add_div,same,column,Nat.mod_add_div]
      exact Nat.ModEq.trans (Nat.ModEq.symm fa) fc
    have ee := reflects m k _ _ hi ((response_read m k a.2 hi).symm.trans odd) _ _ eh
    rw [Nat.pow_add,Nat.mul_comm] at sa sc
    rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr sa),
        Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr sc)] at ee
    apply Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)
    exact (Nat.mod_add_div a.2 (2^m)).symm.trans
      ((congrArg₂ (· + ·) same (congrArg ((2^m)*·) ee)).trans (Nat.mod_add_div c.2 (2^m)))
  · intro r hr
    obtain ⟨small,odd⟩ := mem_filter.mp hr
    let q := inverse m k r y (b+1)
    let n := r+2^m*q
    have pin : n%2^m = r :=
      (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (mem_range.mp small))
    have bound : n < 2^(m+(b+1)) := by
      rw [Nat.pow_add]
      calc
        n < 2^m*(q+1) := by rw [Nat.mul_succ,Nat.add_comm];exact Nat.add_lt_add_right (mem_range.mp small) _
        _ ≤ _ := Nat.mul_le_mul_left _ (inverse_range _ _ _ _ _)
    refine ⟨(m+(b+1),n),(at_depth _ _ _ _ hk).mpr ⟨mem_rows.mpr ⟨bound,?_⟩,?_⟩,pin⟩
    · exact Eq.symm (reaches m k r (b+1) y hi odd)
    · exact (response_fixed m k r q hi).trans odd

theorem odd_card (k b y : ℕ) (hk : 0 < k) (odd : y%2=1) :
    (rows k (b+1) y).card = (deep k (b+1) y).card := by
  apply card_bij (fun n _ => (k.log2+(b+1),n))
  · intro n hn
    exact (at_depth _ _ _ _ hk).mpr ⟨hn,odd_live _ _ _ _ hk odd (mem_rows.mp hn).2⟩
  · exact fun _ _ _ _ he => (Prod.mk.inj he).2
  · intro a ha
    have e : (k.log2+(b+1),a.2) = a := Prod.ext (mem_filter.mp ha).2.symm rfl
    exact ⟨a.2,((at_depth _ _ _ _ hk).mp (e.symm ▸ ha : (k.log2+(b+1),a.2) ∈ deep k (b+1) y)).1,e⟩

end Window.Cover
