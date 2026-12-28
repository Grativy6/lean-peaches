From Stdlib Require Import Arith Bool List.
Require Import Bell Covers Runs Transport Embed Fold Odd Announced Mix.
Definition allN (p:nat->Prop) := forall n,p n.
Definition allF (p:MapN->Prop) := forall f,p f.
Definition allM (p:Mask->Prop) := forall t,p t.
Definition allP (p:(nat->Prop)->Prop) := forall t,p t.
Definition allL (p:list nat->Prop) := forall t,p t.
Definition implies (a b:Prop) := a->b.
Definition both (a b:Prop) := a /\ b.
Definition deny (p:Prop) := ~p.
Definition iffP (a b:Prop) := a<->b.
Definition eqN (a b:nat) := a=b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition twice (a:nat) := 2*a.
Definition plus := Nat.add.
Definition minus := Nat.sub.
Definition parity a:=a mod 2.
Definition leaves a:=2^a.
Definition original n q := exists t, height t<=q /\ Knows n (record n t).
Definition present (w:nat->Prop) := exists i,w i.
Definition inside n (w:nat->Prop) := forall i,w i -> i<n.
Definition long (xs:list nat) := length xs.
Definition built n p:=exists l b a f,Runs n p l b a f.
Definition hasSize n p:=exists r,Size n p r.
Definition nonempty n p:=exists i,inPlay n p i.
Definition splitExists n s xs b:=exists i,i<n /\ balanced s xs b i.

Definition BellLaw : Prop :=
allN (fun n =>
  implies (eqN (parity n) 1)
  (allN (fun q =>
  iffP (original n q) (leN (twice n) (leaves q)))))
.
Definition ClothLaw : Prop :=
allN (fun n => allN (fun s => allP (fun w =>
  implies (ltN 0 n)
  (implies (inside n w)
  (iffP (Private n s w) (Triple w))))))
.
Definition ListLaw : Prop :=
allN (fun n =>
  implies (eqN (parity n) 1)
  (allN (fun q =>
  iffP (fixed n (Legal n) q) (leN n q))))
.
Definition BuildLaw : Prop :=
allN (fun n => allM (fun p =>
  built n p))
.
Definition ExistsLaw : Prop :=
allN (fun n => allM (fun p =>
  hasSize n p))
.
Definition ColorsLaw : Prop :=
allN (fun n => allM (fun p => allN (fun l => allN (fun b => allF (fun a => allF (fun f => allN (fun i =>
  implies (Runs n p l b a f)
  (implies (ltN i l)
  (eqN (parity (a i)) (parity (plus b i)))))))))))
.
Definition NeighborLaw : Prop :=
allN (fun n => allM (fun p => allN (fun l => allN (fun b => allF (fun a => allF (fun f => allN (fun i => allN (fun j =>
  implies (Runs n p l b a f)
  (implies (neighbors n p i j)
  (eqN (f j) (plus (f i) (parity (minus j i)))))))))))))
.
Definition ClosingLaw : Prop :=
allN (fun n => allM (fun p => allN (fun l => allN (fun b => allF (fun a => allF (fun f => allN (fun i => allN (fun j =>
  implies (eqN (parity n) 1)
  (implies (Runs n p l b a f)
  (implies (ends n p i j)
  (both (eqN (f i) 0)
    (eqN (turns l) (plus (f j) (parity (minus (plus n i) j)))))))))))))))
.
Definition UniqueLaw : Prop :=
allN (fun n => allM (fun p => allN (fun r => allN (fun s =>
  implies (Size n p r)
  (implies (Size n p s)
  (eqN r s))))))
.
Definition OddLaw : Prop :=
allN (fun l =>
  implies (ltN 0 l)
  (both (eqN (parity (turns l)) 1)
    (both (leN (turns l) l)
    (leN l (plus (turns l) 1)))))
.
Definition DownLaw : Prop :=
allN (fun n => allM (fun p => allN (fun l => allN (fun b => allF (fun a => allF (fun f => allN (fun r =>
  implies (Runs n p l b a f)
  (implies (ltN 0 r)
  (implies (leN r l)
  (Carries n r (live n p) (Legal r) (embed a r)))))))))))
.
Definition UpLaw : Prop :=
allN (fun n => allM (fun p => allN (fun l => allN (fun b => allF (fun a => allF (fun f =>
  implies (Runs n p l b a f)
  (implies (ltN 0 l)
  (implies (ltN 0 n)
  (Carries (turns l) n (Legal (turns l)) (live n p) (onto n p f (turns l)))))))))))
.
Definition CostsLaw : Prop :=
allN (fun n => allM (fun p => allN (fun r => allN (fun q =>
  implies (Size n p r)
  (both (iffP (adaptive n (live n p) q) (leN (twice r) (leaves q)))
    (iffP (fixed n (live n p) q) (leN r q)))))))
.
Definition PrivacyLaw : Prop :=
allN (fun n => allM (fun p => allN (fun r => allN (fun s =>
  implies (Size n p r)
  (implies (ltN 0 n)
  (iffP (Private n s (inPlay n p)) (leN 3 r)))))))
.
Definition DirectLaw : Prop :=
allN (fun n => allM (fun p => allN (fun s =>
  implies (nonempty n p)
  (iffP (Private n s (inPlay n p)) (deny (adaptive n (live n p) 1))))))
.
Definition EmptyLaw : Prop :=
allN (fun n => allM (fun p => allN (fun q =>
  implies (deny (nonempty n p))
  (both (adaptive n (live n p) q)
    (fixed n (live n p) q)))))
.
Definition WalkLaw : Prop :=
allN (fun n => allL (fun xs => allN (fun s =>
  implies (support n xs)
  (eqN (plus (total s xs n) (total s xs 0)) (long xs)))))
.
Definition DivideLaw : Prop :=
allN (fun n => allN (fun b => allL (fun xs => allN (fun s =>
  implies (support n xs)
  (implies (ltN 0 n)
  (implies (leN (long xs) (twice b))
  (splitExists n s xs b)))))))
.
Definition LocateLaw : Prop :=
allN (fun n => allN (fun s => allL (fun xs =>
  implies (ltN 0 n)
  (implies (support n xs)
  (allN (fun q =>
  iffP (locates n s xs q) (leN (long xs) (leaves q))))))))
.
Definition OppositeLaw : Prop :=
allN (fun j => allN (fun i =>
  eqN (plus (sale 0 j i) (sale 1 j i)) 1))
.
Definition OverlapLaw : Prop :=
allN (fun n => allP (fun w => allP (fun u =>
  implies (present w)
  (implies (present u)
  (iffP (unsplit n w u) (Private n 0 (joined w u)))))))
.
Definition IsolateLaw : Prop :=
allP (fun w => allN (fun j =>
  isolated w j))
.

Theorem bell_law : BellLaw.
Proof. exact Bell.adaptive_iff. Qed.
Theorem cloth_law : ClothLaw.
Proof. exact Covers.private_iff. Qed.
Theorem list_law : ListLaw.
Proof. exact Transport.full_fixed. Qed.
Theorem build_law : BuildLaw.
Proof. exact Runs.scan. Qed.
Theorem exists_law : ExistsLaw.
Proof. exact Runs.exists_size. Qed.
Theorem colors_law : ColorsLaw.
Proof. exact Runs.color. Qed.
Theorem neighbor_law : NeighborLaw.
Proof. exact Odd.step_count. Qed.
Theorem closing_law : ClosingLaw.
Proof. exact Odd.closing. Qed.
Theorem unique_law : UniqueLaw.
Proof. exact Odd.only_size. Qed.
Theorem odd_law : OddLaw.
Proof. exact Runs.odd. Qed.
Theorem down_law : DownLaw.
Proof. exact Embed.down. Qed.
Theorem up_law : UpLaw.
Proof. exact Fold.up. Qed.
Theorem costs_law : CostsLaw.
Proof. exact Odd.all_costs. Qed.
Theorem privacy_law : PrivacyLaw.
Proof. exact Runs.privacy. Qed.
Theorem direct_law : DirectLaw.
Proof. exact Odd.one_book. Qed.
Theorem empty_law : EmptyLaw.
Proof. exact Odd.empty. Qed.
Theorem walk_law : WalkLaw.
Proof. exact Announced.around. Qed.
Theorem divide_law : DivideLaw.
Proof. exact Announced.divide. Qed.
Theorem locate_law : LocateLaw.
Proof. exact Announced.locate_iff. Qed.
Theorem opposite_law : OppositeLaw.
Proof. exact Mix.opposite. Qed.
Theorem overlap_law : OverlapLaw.
Proof. exact Mix.overlap. Qed.
Theorem isolate_law : IsolateLaw.
Proof. exact Mix.two_books. Qed.
