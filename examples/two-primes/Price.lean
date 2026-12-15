import Windows
import Sign
import CleanPeaches.Translation.Receipts

/-! The fixed-width cost of recovering two aligned rows from two full raw rows.
The unknown is one positive integer. The constructor of a code may use it.
The recipient sees only the raw rows, the promised range and the code. -/
noncomputable section
namespace TwoPrimes

open PrimeWorkshop.Eleven CleanPeaches.CorpusReceipt
variable {p q D a b : ℕ} [Fact p.Prime] [Fact q.Prime]

def raw (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (d : ℕ) :=
  (count p d, count q d)
def target (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (d : ℕ) :=
  ((fun u : ℤ => count p d (d*u)), (fun u : ℤ => count q d (d*u)))

def orientation (p : ℕ) [Fact p.Prime] (a : ℕ) : Bool :=
  decide (0 < legendreSym p a)

abbrev Source (p q D : ℕ) := {d : ℕ // Admitted p q D d}

def Fits (p q D bits : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∃ code : Source p q D → Fin (2^bits),
    Decodes (fun d : Source p q D => raw p q d.val)
      (fun d => target p q d.val) code

theorem raw_iff (ha : ¬ p ∣ a) : SameRaw p a b ↔ Match p a b := by
  have cast : (a : ZMod p) = b ↔ a ≡ b [MOD p] := ZMod.natCast_eq_natCast_iff _ _ _
  constructor
  · intro eq
    have e := raw_sign p (nonzero p ha) eq
    push_cast at e
    rcases e with e|e
    · exact Or.inl (cast.mp e.symm)
    · apply Or.inr
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,e,add_neg_cancel]
  · intro m x
    have sq : (a:ZMod p)^2=(b:ZMod p)^2 := by
      rcases m with direct|flip
      · rw [cast.mpr direct]
      · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add] at flip
        rw [eq_neg_of_add_eq_zero_left flip, neg_sq]
    unfold count legendreSym rhs
    push_cast
    rw [sq]

theorem raw_pair (ha : Admitted p q D a) :
    raw p q a = raw p q b ↔ Together p q a b := by
  rw [raw,raw,Prod.mk.injEq]
  change (_ ∧ _) ↔ (Match p a b ∧ Match q a b)
  rw [← raw_iff ha.2.2.1,← raw_iff ha.2.2.2]
  exact and_congr funext_iff funext_iff

theorem turn (lo : 7 ≤ p) (cls : p%4 = 3) (ha : ¬ p ∣ a)
    (h : Match p a b) :
    (orientation p a = orientation p b ↔ a ≡ b [MOD p]) ∧
    (orientation p a ≠ orientation p b ↔ p ∣ a+b) := by
  have direct (e : a ≡ b [MOD p]) : orientation p a = orientation p b := by
    have z := (ZMod.natCast_eq_natCast_iff a b p).mpr e
    unfold orientation legendreSym
    push_cast
    rw [z]
  have flip (e : p ∣ a+b) : orientation p a ≠ orientation p b := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add] at e
    have z : legendreSym p (b:ℤ) = legendreSym p (-(a:ℤ)) := by
      unfold legendreSym
      push_cast
      rw [eq_neg_of_add_eq_zero_right e]
    rw [legendreSym.at_neg (by omega : p ≠ 2), ZMod.χ₄_nat_three_mod_four cls,
      neg_one_mul] at z
    have nz := nonzero p ha
    simp only [orientation,z,ne_eq,decide_eq_decide]
    omega
  exact ⟨⟨fun eq => h.resolve_right (fun bad => flip bad eq), direct⟩,
    ⟨fun neq => h.resolve_left (fun bad => neq (direct bad)),flip⟩⟩

theorem aligned_iff (lo : 7 ≤ p) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    SameAligned p a b ↔ orientation p a = orientation p b := by
  have ca := nonzero p ha
  have cb := nonzero p hb
  rw [same_class p lo ca cb]
  have aa := legendreSym.eq_one_or_neg_one p (mt (legendreSym.eq_zero_iff p _).mpr ca)
  have bb := legendreSym.eq_one_or_neg_one p (mt (legendreSym.eq_zero_iff p _).mpr cb)
  rcases aa with aa|aa <;> rcases bb with bb|bb <;> simp [orientation,aa,bb]

theorem answer (h : Frame p q) (ha : Admitted p q D a) (hb : Admitted p q D b) :
    target p q a = target p q b ↔
    orientation p a = orientation p b ∧ orientation q a = orientation q b := by
  rw [target,target,Prod.mk.injEq,
      ← aligned_iff h.low ha.2.2.1 hb.2.2.1,
      ← aligned_iff (h.low.trans h.lt.le) ha.2.2.2 hb.2.2.2]
  exact and_congr funext_iff funext_iff

/-- Inside one period, different parameters in the same raw group
always require different aligned answers. -/
theorem force (h : Frame p q) (ha : Admitted p q D a) (hb : Admitted p q D b)
    (same : Together p q a b) (apos : a < p*q) (bpos : b < p*q)
    (eq : target p q a = target p q b) : a = b := by
  obtain ⟨e,f⟩ := (answer h ha hb).mp eq
  have u := (turn h.low h.p4 ha.2.2.1 same.1).1.mp e
  have v := (turn (h.low.trans h.lt.le) h.q4 ha.2.2.2 same.2).1.mp f
  exact ((Nat.modEq_and_modEq_iff_modEq_mul h.cop).mp ⟨u,v⟩).eq_of_lt_of_lt apos bpos

def parity (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (x : ℕ) :=
  decide (orientation p x = orientation q x)

/-- The two signs cannot both change below the midpoint. -/
theorem parity_reads (h : Frame p q) (low : 2*D < p*q)
    (ha : Admitted p q D a) (hb : Admitted p q D b) (same : Together p q a b)
    (bit : parity p q a = parity p q b) : target p q a = target p q b := by
  apply (answer h ha hb).mpr
  by_contra different
  have both : orientation p a ≠ orientation p b ∧ orientation q a ≠ orientation q b := by
    unfold parity at bit
    revert different bit
    generalize orientation p a = r, orientation p b = s,
      orientation q a = t, orientation q b = u
    cases r <;> cases s <;> cases t <;> cases u <;> decide
  have u := (turn h.low h.p4 ha.2.2.1 same.1).2.mp both.1
  have v := (turn (h.low.trans h.lt.le) h.q4 ha.2.2.2 same.2).2.mp both.2
  obtain ⟨pa,da,_⟩ := ha
  obtain ⟨pb,db,_⟩ := hb
  have := Nat.le_of_dvd (show 0 < a+b by omega) (h.cop.mul_dvd_of_dvd_of_dvd u v)
  omega

def fee (p q D : ℕ) := if 2*D < p+q then 0 else if 2*D < p*q then 1 else 2

/-- Price of the promised receiver, including both strict boundaries. -/
theorem exact_price (h : Frame p q) (D bits : ℕ) :
    Fits p q D bits ↔ fee p q D ≤ bits := by
  constructor
  · rintro ⟨code,ok⟩
    have separate (i j : ℕ) (hi : Admitted p q D i) (hj : Admitted p q D j)
        (agree : raw p q i = raw p q j) (lt : i < j) (lim : j < p*q) :
        code ⟨i,hi⟩ ≠ code ⟨j,hj⟩ := by
      intro same
      have eq := (decodes_iff ..).mp ok ⟨i,hi⟩ ⟨j,hj⟩ agree same
      exact lt.ne (force h hi hj ((raw_pair hi).mp agree) (lt.trans lim) lim eq)
    unfold fee
    split
    · omega
    next above =>
      split
      · by_contra! bad
        obtain ⟨a,b,ha,hb,e,lt,lim⟩ := first_pair h (le_of_not_gt above)
        have neq := separate a b ha hb ((raw_pair ha).mpr e) lt lim
        have val : 2^bits = (1:ℕ) := by rw [show bits=0 by omega]; decide
        have x := (code ⟨a,ha⟩).isLt
        have y := (code ⟨b,hb⟩).isLt
        apply neq
        apply Fin.ext
        omega
      next middle =>
        by_contra! bad
        obtain ⟨a,b,c,ha,hb,hc,ab,ac,i,j,lim⟩ := three h (le_of_not_gt middle)
        have u := (raw_pair ha).mpr ab
        have v := (raw_pair ha).mpr ac
        have d := separate _ _ ha hb u i (j.trans lim)
        have e := separate _ _ ha hc v (i.trans j) lim
        have f := separate _ _ hb hc (u.symm.trans v) j lim
        have size : 2^bits ≤ (2:ℕ) := by interval_cases bits <;> decide
        have x := (code ⟨a,ha⟩).isLt
        have y := (code ⟨b,hb⟩).isLt
        have z := (code ⟨c,hc⟩).isLt
        replace d := mt Fin.ext d
        replace e := mt Fin.ext e
        replace f := mt Fin.ext f
        omega
  · intro price
    unfold fee at price
    split at price
    next small =>
      refine ⟨fun _ => ⟨0, pow_pos (by decide) bits⟩, (decodes_iff ..).mpr ?_⟩
      rintro ⟨a,ha⟩ ⟨b,hb⟩ same _
      have left := ha.2.1
      have right := hb.2.1
      have v := (raw_pair ha).mp same
      rcases lt_trichotomy a b with lo|eq|hi
      · have := first_lower h lo v
        omega
      · subst b; rfl
      · have := first_lower h hi (together_symm v)
        omega
    next large =>
      split at price
      next low =>
        have size : (2:ℕ) ≤ 2^bits := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) price
        refine ⟨fun x => ⟨(parity p q x.val).toNat, ?_⟩, ?_⟩
        · cases parity p q x.val <;> simp; omega
        · apply (decodes_iff ..).mpr
          rintro ⟨a,ha⟩ ⟨b,hb⟩ same tag
          have inj (j k : Bool) : j.toNat = k.toNat → j = k := by
            cases j <;> cases k <;> decide
          exact parity_reads h low ha hb ((raw_pair ha).mp same)
            (inj _ _ (congrArg Fin.val tag))
      next high =>
        have size : (4:ℕ) ≤ 2^bits :=
          Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) price
        let label (i : ℕ) := 2*(orientation p i).toNat + (orientation q i).toNat
        have small (i : ℕ) : label i < 2^bits := by
          unfold label
          cases orientation p i <;> cases orientation q i <;> simp <;> omega
        refine ⟨fun x => ⟨label x.val,small _⟩, (decodes_iff ..).mpr ?_⟩
        rintro ⟨a,ha⟩ ⟨b,hb⟩ _ tag
        apply (answer h ha hb).mpr
        have eq : label a = label b := congrArg Fin.val tag
        unfold label at eq
        revert eq
        generalize orientation p a = r, orientation p b = s,
          orientation q a = t, orientation q b = u
        cases r <;> cases s <;> cases t <;> cases u <;> decide

end TwoPrimes
