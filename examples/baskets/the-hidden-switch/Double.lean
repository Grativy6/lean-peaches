import ModePairs
namespace Switch
open RunNames Retired Parcel OneStep Calls

def slow := 228
def fast := 184
def buy (label : Bool) (slots lists cost : Nat) :=
  ∃ n,n≤lists ∧ ∃ f q, recorded reserve reserve 42 n f ∧ tests n f q label slots ∧
    bill n (q false) + bill n (q true) ≤ cost

def FullPriceLaw : Prop :=
allB (fun label => allN (fun slots => allN (fun n => allN (fun cost =>
   implies (ltN fourteen slots) (iffP (buy label slots n cost)
     (eitherBits (both (leN seven n) (leN slow cost))
                 (both (leN eight n) (leN fast cost))))))))

def DeviceLaw : Prop :=
allB (fun label => allN (fun cost =>
    both (iffP (buy label (power four) seven cost) (leN slow cost))
         (iffP (buy label (power four) eight cost) (leN fast cost))))

def BoundLaw : Prop :=
allN (fun n => allPanels (fun f => allQueries (fun q => allB (fun label =>
   implies (recorded reserve reserve fortyTwo n f)
     (implies (tests n f q label (power four))
       (both (leN ninetyTwo (bill n (q off))) (leN ninetyTwo (bill n (q lit)))))))))

def SafeLaw : Prop :=
allN (fun slots => allB (fun label =>
  both (tests seven (truth Short) (twice (ask Short)) label slots)
       (tests eight (truth Cheap) (twice (ask Cheap)) label slots)))

theorem universal (n : Nat) (f q : Panel) (label : Bool) (slots : Nat)
    (ok : Detect 42 15 15 n f q) : tests n f (twice q) label slots := by
  intro g _ h
  apply (usable_law _ _).mpr
  exact fun i j x y b d mode eq => duplicate_law n f q label ok i j x y b d mode (h _ _ x y b d mode eq)

theorem safe_law : SafeLaw := by
  intro slots label
  exact ⟨universal 7 _ _ label slots Calls.short_law.2.1,universal 8 _ _ label slots cheap_law.2.1⟩

theorem full_price_law : FullPriceLaw := by
  intro label slots n c spare
  change buy label slots n c ↔ (7≤n ∧ 228≤c) ∨ (8≤n ∧ 184≤c)
  constructor
  · rintro ⟨j,l,f,q,r,h,fee⟩
    have exposed := (spare_law j f q label slots spare r).mp h
    have need (b : Bool) : 7≤j ∧ 92≤bill j (q b) ∧ (j≤7 → 114≤bill j (q b)) :=
      ⟨Calls.ceiling_law j f (q b) r (section_law _ _ _ _ exposed b), bill_law j f (q b) r (section_law _ _ _ _ exposed b)⟩
    have e := need false
    have t := need true
    by_cases a : j≤7
    · left;have x := e.2.2 a;have y := t.2.2 a;omega
    · right;omega
  · rintro (⟨l,c1⟩|⟨l,c2⟩)
    · refine ⟨7,l,_,_,Calls.short_law.1,(safe_law slots label).1,?_⟩
      change bill 7 (ask Short) + bill 7 (ask Short) ≤ c
      have eq : bill 7 (ask Short)=114 := Calls.short_law.2.2
      omega
    · refine ⟨8,l,_,_,cheap_law.1,(safe_law slots label).2,?_⟩
      change bill 8 (ask Cheap) + bill 8 (ask Cheap) ≤ c
      have eq : bill 8 (ask Cheap)=92 := cheap_law.2.2
      omega

theorem device_law : DeviceLaw := by
  intro label c
  have h := full_price_law label (power 4) 7 c (show 14<16 by decide)
  have u := full_price_law label (power 4) 8 c (show 14<16 by decide)
  change buy label (power 4) 7 c ↔ (7≤7 ∧ 228≤c) ∨ (8≤7 ∧ 184≤c) at h
  change buy label (power 4) 8 c ↔ (7≤8 ∧ 228≤c) ∨ (8≤8 ∧ 184≤c) at u
  change (buy label (power 4) 7 c ↔ 228≤c) ∧ (buy label (power 4) 8 c ↔ 184≤c)
  rw [h,u];omega

theorem bound_law : BoundLaw := by
  intro n f q label r h
  have sep := (spare_law n f q label (power 4) (show 14<16 by decide) r).mp h
  have low (b : Bool) := (bill_law _ _ _ r (section_law _ _ _ _ sep b)).1
  exact ⟨low false,low true⟩
end Switch
