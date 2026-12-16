import Rank

/-! When both parties know the test number, the sender can choose
a new color scheme for that test, even without seeing the target or
the last reading. Only the earlier gcd travels through the code. -/
namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open CleanPeaches.CorpusReceipt
open Finset

def possible (d y : ℕ) := (high d y).filter (fun p => y ∣ (p+d).choose (d+1))

variable {d y k p : ℕ}

/-- Exact possible targets given the last reading alone, with fixed gap. -/
theorem candidate (pos : 0 < y) :
    p ∈ possible d y ↔ ∃ a : AtGap d, a.val.p = p ∧ current a.val = y := by
  rw [possible,mem_filter,member pos]
  constructor
  · rintro ⟨⟨⟨pr,div⟩,big⟩,read⟩
    let w : Case := ⟨p+d,p,y,direct pr big,div⟩
    have eq : gap w = d := by simp [gap,w]
    refine ⟨⟨w,eq⟩,rfl,?_⟩
    change current w = y
    rw [current,ask,eq]
    exact Nat.gcd_eq_left read
  · rintro ⟨⟨w,h⟩,rfl,rfl⟩
    change gap w = d at h
    subst d
    change ((Nat.Prime w.p ∧ w.p ∣ current w) ∧ gap w+1 < w.p) ∧
      current w ∣ (w.p+gap w).choose (gap w+1)
    rw [show w.p+gap w=w.n by unfold gap; exact Nat.add_sub_of_le w.ok.2.1]
    exact ⟨⟨⟨w.ok.1,divides w⟩,w.ok.2.2⟩,Nat.gcd_dvd_right ..⟩

theorem contains (a : AtGap d) : a.val.p ∈ possible d (current a.val) :=
  (candidate (positive _)).mpr ⟨a,rfl,rfl⟩

theorem count (cap : Width d k) (pos : 0 < y) : (possible d y).card ≤ k := by
  apply cap
  · intro q m
    exact ⟨((member pos).mp (mem_filter.mp m).1).1.1,
      ((member pos).mp (mem_filter.mp m).1).2⟩
  · refine ⟨y,?_⟩
    intro q m
    obtain ⟨a,h,t⟩ := (candidate pos).mp m
    exact ⟨a.val,h,a.property,t⟩

def orderAt (d y p : ℕ) := ((possible d y).filter (· < p)).card

theorem grow {q : ℕ} (m : p ∈ possible d y) (lt : p < q) :
    orderAt d y p < orderAt d y q := by
  apply card_lt_card
  constructor
  · intro u mu
    exact mem_filter.mpr ⟨(mem_filter.mp mu).1,(mem_filter.mp mu).2.trans lt⟩
  · exact fun sub => (lt_irrefl p) (mem_filter.mp (sub (mem_filter.mpr ⟨m,lt⟩))).2

theorem fits (cap : Width d k) (a : AtGap d) : orderAt d (current a.val) a.val.p < k := by
  refine lt_of_lt_of_le (card_lt_card ?_) (count cap (positive a.val))
  exact ⟨filter_subset ..,fun sub => (lt_irrefl a.val.p)
    (mem_filter.mp (sub (contains a))).2⟩

def color (d k g p : ℕ) : ZMod k :=
  orderAt d (reading (p+d) g (d+1)) p

theorem actual (a : AtGap d) :
    color d k a.val.g a.val.p = (orderAt d (current a.val) a.val.p : ZMod k) := by
  have h := a.property
  have le := a.val.ok.2.1
  have eq : a.val.p+d = a.val.n := by unfold gap at h;omega
  rw [color,current,ask,h,eq]

def Aware (d : ℕ) {T : Type} (f : ℕ → ℕ → T) :=
  WithTest d (fun w => f w.g (prior w))

theorem enough [NeZero k] (cap : Width d k) :
    Aware d (fun g => stamp d (color d k g)) := by
  apply (decodes_iff ..).mpr
  intro a b tag same
  change stamp d (color d k a.val.g) (prior a.val) =
    stamp d (color d k b.val.g) (prior b.val) at tag
  have g : a.val.g = b.val.g := congrArg Prod.fst same
  have last : current a.val = current b.val := congrArg Prod.snd same
  have names : color d k a.val.g a.val.p = color d k b.val.g b.val.p := by
    rw [←difference a (color d k a.val.g),←difference b (color d k b.val.g),last,tag,g]
  rw [actual,actual] at names
  have eq := congrArg ZMod.val names
  rw [ZMod.val_natCast_of_lt (fits cap a),ZMod.val_natCast_of_lt (fits cap b),last] at eq
  change a.val.p = b.val.p
  rcases lt_trichotomy a.val.p b.val.p with lt|e|gt
  · have m := contains a
    rw [last] at m
    exact False.elim ((grow m lt).ne eq)
  · exact e
  · exact False.elim ((grow (contains b) gt).ne eq.symm)

theorem common_test {S : Finset ℕ} (good : allowed d S) (tie : shares d S) {q : ℕ}
    (m : q ∈ S) :
    ∃ a : AtGap d, a.val.p = q ∧ a.val.g = S.prod id ∧ current a.val = S.prod id := by
  let w : Case := ⟨q+d,q,S.prod id,direct (good _ m).1 (good _ m).2,dvd_prod_of_mem id m⟩
  have eq : gap w=d := by simp [gap,w]
  refine ⟨⟨w,eq⟩,rfl,rfl,?_⟩
  change current w = S.prod id
  rw [current,ask,eq]
  exact product_reading good (necessary tie) m

theorem needed {T : Type} [Fintype T] {f : ℕ → ℕ → T} (ok : Aware d f) :
    Width d (Fintype.card T) := by
  classical
  intro S good tie
  let tag := fun q => f (S.prod id) (reading (q+d) (S.prod id) d)
  have witness (q : ℕ) (m : q ∈ S) : ∃ a : AtGap d, a.val.p=q ∧
      a.val.g=S.prod id ∧ current a.val=S.prod id ∧ f a.val.g (prior a.val) = tag q := by
    obtain ⟨a,key,g,y⟩ := common_test good tie m
    have h := a.property
    have le := a.val.ok.2.1
    have eq : a.val.n = q+d := by unfold gap at h;omega
    exact ⟨a,key,g,y,by rw [prior,h,g,eq]⟩
  have inj : Set.InjOn tag S := by
    intro i hi j hj e
    obtain ⟨a,u,v,y,w⟩ := witness i hi
    obtain ⟨b,l,r,z,t⟩ := witness j hj
    have n : a.val.p=b.val.p := (decodes_iff ..).mp ok a b (w.trans (e.trans t.symm))
      (Prod.ext (v.trans r.symm) (y.trans z.symm))
    exact u.symm.trans (n.trans l)
  rw [←card_image_of_injOn inj]
  exact card_le_univ _

theorem shared_price [NeZero k] :
    (∃ f : ℕ → ℕ → ZMod k, Aware d f) ↔ Width d k := by
  constructor
  · rintro ⟨_,h⟩
    simpa only [ZMod.card] using needed h
  · exact fun cap => ⟨_,enough cap⟩

#print axioms candidate
#print axioms shared_price
end PrimeWorkshop.Loop
