From Stdlib Require Import Arith Bool.
Require Readers Neighbour Price PrivatePair.
Definition graph := Neighbour.problem.
Definition leaf := Neighbour.leaf.
Definition degree := Neighbour.degree.
Definition flexible := Neighbour.flexible.
Definition allL (p:Neighbour.Labels->Prop) := forall l,p l.
Definition allG (p:Readers.Game->Prop) := forall u,p u.
Definition allN (p:nat->Prop) := forall n,p n.
Definition allB (p:bool->Prop) := forall b,p b.
Definition allW u (p:Readers.world u->Prop) := forall x,p x.
Definition allC u (p:Readers.code u->Prop) := forall b,p b.
Definition allD u (p:Readers.decoder u->Prop) := forall d,p d.
Definition allS u (p:Readers.bank u->Prop) := forall s,p s.
Definition allK u (p:(Readers.code u->nat)->Prop) := forall k,p k.
Definition allP u (p:(Readers.world u->nat)->Prop) := forall f,p f.
Definition allR u (p:(nat->Readers.world u)->Prop) := forall f,p f.
Definition allM u (p:(nat->nat->Readers.world u)->Prop) := forall f,p f.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition iffP (p q:Prop) := p<->q.
Definition deny (p:Prop) := ~p.
Definition eqB (a b:bool) := a=b.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition diff (x y:nat) := x<>y.
Definition powTwo (n:nat) := 2^n.
Definition good := Readers.sufficient.
Definition apart := Readers.proper.
Definition used := Readers.active.
Definition masks := Readers.changes.
Definition reads := Readers.serves.
Definition valid := Readers.sound.
Definition share := Readers.common.
Definition agree := Readers.agrees.
Definition table := Readers.generous.
Definition route := Readers.routed.
Definition enough := Readers.selects.
Definition seats := Price.seats.
Definition groups := Price.blocks.
Definition upfront := Price.advance.
Definition hint := Price.keyed.
Definition later := Price.later.
Definition shown := PrivatePair.shown.
Definition hidden := PrivatePair.hidden.
Definition covers := PrivatePair.covers.
Definition five := PrivatePair.five.

Definition EdgeLaw : Prop :=
  allL (fun l => allN (fun r => allC (graph l r) (fun b =>
    iffP (good (graph l r) b) (apart (graph l r) b))))
.

Definition LeafLaw : Prop :=
  allL (fun l => allN (fun r => given (leN 2 r) (
    reads (graph l r) (degree l) (leaf l))))
.

Definition FlipLaw : Prop :=
  allL (fun l => allN (fun r => given (leN 2 r) (
    allC (graph l r) (fun b =>
    iffP (good (graph l r) b) (masks (graph l r) (leaf l) b)))))
.

Definition FixedLaw : Prop :=
  allL (fun l => allN (fun r => given (leN 2 r) (
    allC (graph l r) (fun b =>
    iffP (reads (graph l r) (degree l) b)
      (allW (graph l r) (fun x => either (eqB (b x) (leaf l x)) (flexible l x)))))))
.

Definition IsolatedLaw : Prop :=
  allL (fun l => allN (fun r => given (leN 2 r) (
    allW (graph l r) (fun x => given (flexible l x) (
    deny (used (graph l r) x))))))
.

Definition ProperLaw : Prop :=
  allG (fun u => allC u (fun b =>
    iffP (good u b) (apart u b)))
.

Definition MaskLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allC u (fun b =>
    iffP (good u b) (masks u a b)))))
.

Definition SharedLaw : Prop :=
  allG (fun u => allS u (fun s =>
    iffP (share u s) (both (valid u s)
      (allC u (fun a => allC u (fun b => given (s a) (given (s b) (agree u a b))))))))
.

Definition RouteLaw : Prop :=
  allG (fun u => allS u (fun s => allK u (fun k =>
    iffP (route u s k) (both (valid u s) (enough u s k)))))
.

Definition LargestLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allC u (fun b =>
    iffP (reads u (table u a) b) (agree u a b)))))
.

Definition DominanceLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allD u (fun d => given (reads u d a) (allC u (fun b =>
    given (reads u d b) (
    reads u (table u a) b)))))))
.

Definition AdvanceLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allN (fun n => allP u (fun p => allR u (fun v =>
    given (seats u n p v) (allN (fun m =>
    iffP (upfront u m) (leN (powTwo n) m)))))))))
.

Definition GroupLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allN (fun n => allP u (fun g => allP u (fun p =>
    allM u (fun v => allN (fun j => given (groups u n g p v j) (
    allN (fun m =>
    iffP (hint u g m) (leN (powTwo n) m)))))))))))
.

Definition LateLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allW u (fun x => given (used u x) (allB (fun q =>
    allN (fun m =>
    iffP (later u q m) (leN 2 m))))))))
.

Definition PublicLaw : Prop :=
  allN (fun m =>
    iffP (shown m) (leN 4 m))
.

Definition PrivateLaw : Prop :=
  allN (fun m =>
    iffP (hidden m) (leN 5 m))
.

Definition FiveLaw : Prop :=
  allN (fun i => allN (fun j => given (ltN i 4) (
    given (ltN j 4) (given (diff i j) (
    covers five 5 i j)))))
.

Theorem edge_law : EdgeLaw.
Proof.
  intros l r b. exact (Readers.proper_iff (graph l r) b).
Qed.

Theorem leaf_law : LeafLaw.
Proof.
  exact Neighbour.leaf_correct.
Qed.

Theorem flip_law : FlipLaw.
Proof.
  intros l r h b. exact (Readers.mask_iff (graph l r) (leaf l) (Neighbour.leaf_sufficient l r h) b).
Qed.

Theorem fixed_law : FixedLaw.
Proof.
  exact Neighbour.fixed_iff.
Qed.

Theorem isolated_law : IsolatedLaw.
Proof.
  exact Neighbour.flexible_isolated.
Qed.

Theorem proper_law : ProperLaw.
Proof.
  exact Readers.proper_iff.
Qed.

Theorem mask_law : MaskLaw.
Proof.
  exact Readers.mask_iff.
Qed.

Theorem shared_law : SharedLaw.
Proof.
  exact Readers.common_iff.
Qed.

Theorem route_law : RouteLaw.
Proof.
  exact Readers.routed_iff.
Qed.

Theorem largest_law : LargestLaw.
Proof.
  exact Readers.largest.
Qed.

Theorem dominance_law : DominanceLaw.
Proof.
  exact Readers.maximal.
Qed.

Theorem advance_law : AdvanceLaw.
Proof.
  exact Price.advance_iff.
Qed.

Theorem group_law : GroupLaw.
Proof.
  exact Price.grouped_iff.
Qed.

Theorem late_law : LateLaw.
Proof.
  exact Price.later_iff.
Qed.

Theorem public_law : PublicLaw.
Proof.
  exact PrivatePair.public_price.
Qed.

Theorem private_law : PrivateLaw.
Proof.
  exact PrivatePair.private_price.
Qed.

Theorem five_law : FiveLaw.
Proof.
  intros i j a b c. exact (PrivatePair.five_works 5 i j (le_n _) a b c).
Qed.
