import Mix
namespace Cloth
open Bell Covers Gaps
def allN (p : Nat → Prop) := ∀ n,p n
def allF (p : MapN → Prop) := ∀ f,p f
def allM (p : Mask → Prop) := ∀ t,p t
def allP (p : (Nat → Prop) → Prop) := ∀ t,p t
def allL (p : List Nat → Prop) := ∀ t,p t
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def deny (a : Prop) := ¬a
def iffP (a b : Prop) := a ↔ b
def eqN (a b : Nat) := a=b
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def twice (a : Nat) := 2*a
def plus (a b : Nat) := a+b
def minus (a b : Nat) := a-b
def parity (a : Nat) := a%2
def leaves (a : Nat) := 2^a
def original (n q : Nat) := ∃ t, height t ≤ q ∧ Knows n (record n t)
def present (w : Nat → Prop) := ∃ i,w i
def inside (n : Nat) (w : Nat → Prop) := ∀ i, w i → i<n
def long (xs : List Nat) := xs.length
def built (n : Nat) (p : Mask) := ∃ l b a f, Runs n p l b a f
def hasSize (n : Nat) (p : Mask) := ∃ r, Size n p r
def nonempty (n : Nat) (p : Mask) := ∃ i, inPlay n p i
def splitExists (n s : Nat) (xs : List Nat) (b : Nat) := ∃ i<n, balanced s xs b i

def BellLaw : Prop :=
allN (fun n =>
  implies (eqN (parity n) 1)
  (allN (fun q =>
  iffP (original n q) (leN (twice n) (leaves q)))))
def ClothLaw : Prop :=
allN (fun n => allN (fun s => allP (fun w =>
  implies (ltN 0 n)
  (implies (inside n w)
  (iffP (Private n s w) (Triple w))))))
def ListLaw : Prop :=
allN (fun n =>
  implies (eqN (parity n) 1)
  (allN (fun q =>
  iffP (fixed n (Legal n) q) (leN n q))))
def BuildLaw : Prop :=
allN (fun n => allM (fun p =>
  built n p))
def ExistsLaw : Prop :=
allN (fun n => allM (fun p =>
  hasSize n p))
def ColorsLaw : Prop :=
allN (fun n => allM (fun p => allN (fun l => allN (fun b => allF (fun a => allF (fun f => allN (fun i =>
  implies (Runs n p l b a f)
  (implies (ltN i l)
  (eqN (parity (a i)) (parity (plus b i)))))))))))
def NeighborLaw : Prop :=
allN (fun n => allM (fun p => allN (fun l => allN (fun b => allF (fun a => allF (fun f => allN (fun i => allN (fun j =>
  implies (Runs n p l b a f)
  (implies (neighbors n p i j)
  (eqN (f j) (plus (f i) (parity (minus j i)))))))))))))
def ClosingLaw : Prop :=
allN (fun n => allM (fun p => allN (fun l => allN (fun b => allF (fun a => allF (fun f => allN (fun i => allN (fun j =>
  implies (eqN (parity n) 1)
  (implies (Runs n p l b a f)
  (implies (ends n p i j)
  (both (eqN (f i) 0)
    (eqN (turns l) (plus (f j) (parity (minus (plus n i) j)))))))))))))))
def UniqueLaw : Prop :=
allN (fun n => allM (fun p => allN (fun r => allN (fun s =>
  implies (Size n p r)
  (implies (Size n p s)
  (eqN r s))))))
def OddLaw : Prop :=
allN (fun l =>
  implies (ltN 0 l)
  (both (eqN (parity (turns l)) 1)
    (both (leN (turns l) l)
    (leN l (plus (turns l) 1)))))
def DownLaw : Prop :=
allN (fun n => allM (fun p => allN (fun l => allN (fun b => allF (fun a => allF (fun f => allN (fun r =>
  implies (Runs n p l b a f)
  (implies (ltN 0 r)
  (implies (leN r l)
  (Carries n r (live n p) (Legal r) (embed a r)))))))))))
def UpLaw : Prop :=
allN (fun n => allM (fun p => allN (fun l => allN (fun b => allF (fun a => allF (fun f =>
  implies (Runs n p l b a f)
  (implies (ltN 0 l)
  (implies (ltN 0 n)
  (Carries (turns l) n (Legal (turns l)) (live n p) (onto n p f (turns l)))))))))))
def CostsLaw : Prop :=
allN (fun n => allM (fun p => allN (fun r => allN (fun q =>
  implies (Size n p r)
  (both (iffP (adaptive n (live n p) q) (leN (twice r) (leaves q)))
    (iffP (fixed n (live n p) q) (leN r q)))))))
def PrivacyLaw : Prop :=
allN (fun n => allM (fun p => allN (fun r => allN (fun s =>
  implies (Size n p r)
  (implies (ltN 0 n)
  (iffP (Private n s (inPlay n p)) (leN 3 r)))))))
def DirectLaw : Prop :=
allN (fun n => allM (fun p => allN (fun s =>
  implies (nonempty n p)
  (iffP (Private n s (inPlay n p)) (deny (adaptive n (live n p) 1))))))
def EmptyLaw : Prop :=
allN (fun n => allM (fun p => allN (fun q =>
  implies (deny (nonempty n p))
  (both (adaptive n (live n p) q)
    (fixed n (live n p) q)))))
def WalkLaw : Prop :=
allN (fun n => allL (fun xs => allN (fun s =>
  implies (support n xs)
  (eqN (plus (total s xs n) (total s xs 0)) (long xs)))))
def DivideLaw : Prop :=
allN (fun n => allN (fun b => allL (fun xs => allN (fun s =>
  implies (support n xs)
  (implies (ltN 0 n)
  (implies (leN (long xs) (twice b))
  (splitExists n s xs b)))))))
def LocateLaw : Prop :=
allN (fun n => allN (fun s => allL (fun xs =>
  implies (ltN 0 n)
  (implies (support n xs)
  (allN (fun q =>
  iffP (locates n s xs q) (leN (long xs) (leaves q))))))))
def OppositeLaw : Prop :=
allN (fun j => allN (fun i =>
  eqN (plus (sale 0 j i) (sale 1 j i)) 1))
def OverlapLaw : Prop :=
allN (fun n => allP (fun w => allP (fun u =>
  implies (present w)
  (implies (present u)
  (iffP (unsplit n w u) (Private n 0 (joined w u)))))))
def IsolateLaw : Prop :=
allP (fun w => allN (fun j =>
  isolated w j))

theorem bell_law : BellLaw := by
  intro _; exact Bell.adaptive_iff
theorem cloth_law : ClothLaw := by
  intro _ _ _; exact Covers.private_iff
theorem list_law : ListLaw := by
  intro _; exact Gaps.full_fixed
theorem build_law : BuildLaw := by
  exact Gaps.scan
theorem exists_law : ExistsLaw := by
  exact Gaps.exists_size
theorem colors_law : ColorsLaw := by
  intro _ _ _ _ _ _ _ h g; exact Gaps.color h g
theorem neighbor_law : NeighborLaw := by
  intro _ _ _ _ _ _ _ _; exact Gaps.step_count
theorem closing_law : ClosingLaw := by
  intro _ _ _ _ _ _ _ _; exact Gaps.closing
theorem unique_law : UniqueLaw := by
  intro _ _ _ s; exact Gaps.only_size s
theorem odd_law : OddLaw := by
  intro _; exact Gaps.odd
theorem down_law : DownLaw := by
  intro _ _ _ _ _ _ _; exact Gaps.down
theorem up_law : UpLaw := by
  intro _ _ _ _ _ _; exact Gaps.up
theorem costs_law : CostsLaw := by
  intro _ _ _ q h; exact Gaps.all_costs h q
theorem privacy_law : PrivacyLaw := by
  intro _ _ _ s h g; exact Gaps.privacy h g s
theorem direct_law : DirectLaw := by
  intro _ _ s; exact Gaps.one_book s
theorem empty_law : EmptyLaw := by
  intro _ _ q h; exact Gaps.empty h q
theorem walk_law : WalkLaw := by
  intro _ _ s h; exact Gaps.around h s
theorem divide_law : DivideLaw := by
  intro _ _ _ s h g l; exact Gaps.divide h g l s
theorem locate_law : LocateLaw := by
  intro _ _ _; exact Gaps.locate_iff
theorem opposite_law : OppositeLaw := by
  exact Gaps.opposite
theorem overlap_law : OverlapLaw := by
  exact Gaps.overlap
theorem isolate_law : IsolateLaw := by
  exact Gaps.two_books
end Cloth
