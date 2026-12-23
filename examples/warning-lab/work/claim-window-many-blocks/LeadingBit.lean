import CommonSlope
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u t d r i g v x y p j : ℕ}

theorem exact_gap (f : splitAtBit x y j) :
    ∃ b : R, Block.One b ∧ (x:R)-y=2^j*b := by
  rcases le_total y x with ge|ge
  · obtain ⟨a,oa,A⟩ := depth_form (show HasDepth (x-y) j from
      ⟨(Nat.modEq_iff_dvd' ge).mp f.1.symm,fun h => f.2 ((Nat.modEq_iff_dvd' ge).mpr h).symm⟩)
    refine ⟨_,Block.One.ofOdd oa,?_⟩
    rw [←Nat.cast_sub ge,A,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨a,oa,A⟩ := depth_form (show HasDepth (y-x) j from
    ⟨(Nat.modEq_iff_dvd' ge).mp f.1,fun h => f.2 ((Nat.modEq_iff_dvd' ge).mpr h)⟩)
  refine ⟨_,(negative_one 1).mul (Block.One.ofOdd oa),?_⟩
  rw [←neg_sub (y:R) x,←Nat.cast_sub ge,A,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem normalized_digit (a b : ℕ) (c : R) (f : HasDepth (bill d i) v)
    (e : (bill d i:R)*((a:R)-b)=2^(p+v)*c) :
    a≡b [MOD 2^p] ∧ (a≡b [MOD 2^(p+1)] ↔ (2:R)∣c) := by
  rw [←cast_same,←cast_same,←charges (p:=p+1) f,←charges (p:=p) f,e,show p+1+v=p+v+1 by omega,pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ two_ne)]
  exact ⟨dvd_mul_right _ _,Iff.rfl⟩

theorem pay_digit (h : Regular u t r) (b : Edge u t d g i v) :
    ∃ c : R, ∀ x y p j, LaneAt g i x → LaneAt g i y → splitAtBit x y j →
      p+v=u+2*t+j →
      left u d r x y ≡ left u d r y x [MOD 2^p] ∧
      (left u d r x y ≡ left u d r y x [MOD 2^(p+1)] ↔ (2:R)∣c) := by
  obtain ⟨c,C⟩ := common_rate h b
  refine ⟨c,fun x y p j X Y f pay => ?_⟩
  obtain ⟨z,Z⟩ := C x y X Y
  obtain ⟨q,oq,Q⟩ := exact_gap f
  rw [Q,←mul_assoc,←pow_add,←pay,mul_assoc] at Z
  have div : (2:R)∣q*(c+2*z) ↔ (2:R)∣c := by
    rw [mul_comm q]
    exact (oq.cancel 1 _).trans (dvd_add_left (dvd_mul_right _ _))
  exact (normalized_digit _ _ _ b.price Z).imp_right (fun e => e.trans div)

theorem bill_divides (pi : 0 < i) (le : i≤d) : bill d i∣Nat.lcmUpto d := by
  have e := Nat.add_one_mul_choose_eq (d-1) (i-1)
  rw [Nat.sub_add_cancel (by omega : 1≤d),Nat.sub_add_cancel pi,mul_comm _ i] at e
  rw [bill,e]
  exact Chebyshev.mul_choose_dvd_lcmUpto pi.ne' le

theorem Edge.bill_bound (b : Edge u t d g i v) : v≤g+1 := by
  have h := dvd_trans b.price.1 (bill_divides b.odd.pos b.inside)
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
    Nat.factorization_lcmUpto _ Nat.prime_two] at h
  have p := b.odd.pos.trans_le b.inside
  have e := (Nat.le_log_iff_pow_le (by decide : 1<2) p.ne').mp h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (e.trans b.fits)

def testBit (u t g v : ℕ) := u+2*t+(g+1)-v
def delayed (u t d r g i v : ℕ) :=
  left u d r i (i+window g) ≡ left u d r (i+window g) i [MOD 2^(testBit u t g v+1)]

theorem test_pair (g i : ℕ) :
    LaneAt g i i ∧ LaneAt g i (i+window g) ∧ splitAtBit i (i+window g) (g+1) := by
  have h := first_new i (g+1)
  exact ⟨⟨le_rfl,Nat.ModEq.refl _⟩,⟨Nat.le_add_right _ _,h.1.symm⟩,h⟩

theorem one_pair (h : Regular u t r) (b : Edge u t d g i v)
    (X : LaneAt g i x) (Y : LaneAt g i y) (first : splitAtBit x y j)
    (pay : p+v=u+2*t+j) :
    left u d r x y ≡ left u d r y x [MOD 2^p] ∧
      (left u d r x y ≡ left u d r y x [MOD 2^(p+1)] ↔ delayed u t d r g i v) := by
  obtain ⟨c,C⟩ := pay_digit h b
  obtain ⟨s,S⟩ := C x y p j X Y first pay
  obtain ⟨f,F,G⟩ := test_pair g i
  have e : testBit u t g v+v=u+2*t+(g+1) := by
    have := b.bill_bound;unfold testBit;omega
  exact ⟨s,S.trans (C _ _ _ _ f F G e).2.symm⟩

end Window.Many
