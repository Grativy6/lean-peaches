From Stdlib Require Import Arith PeanoNat List Lia Bool.
Require Track Edges Orders Usage LocalRule Descending Badges.

Definition Plan := Track.Plan.
Definition Rule := LocalRule.Rule.
Definition Unary := nat->bool.
Definition allN (f:nat->Prop) := forall i,f i.
Definition allPlans (f:Plan->Prop) := forall s,f s.
Definition allRules (f:Rule->Prop) := forall r,f r.
Definition someRule (f:Rule->Prop) := exists r,f r.
Definition allUnary (f:Unary->Prop) := forall r,f r.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition given (p q:Prop) := p -> q.
Definition iffP (p q:Prop) := p <-> q.
Definition deny (p:Prop) := ~p.
Definition eqN (a b:nat) := a=b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition inc := S.
Definition legal := Track.legal.
Definition valid := Track.valid.
Definition label := Track.tag.
Definition uses := Usage.uses.
Definition price := Track.price.
Definition fits := Track.accepts.
Definition swap := Edges.swap.
Definition base := Orders.descending.
Definition reverse := Orders.backwards.
Definition low := Orders.shortest.
Definition patternAt := Edges.prototype.
Definition choice := LocalRule.choose.
Definition changed := Descending.change.
Definition decideWith := LocalRule.decision.
Definition unary i (r:Unary) := LocalRule.decidesOne 7 i r.
Definition yes (r:Rule) a b := r a b=true.
Definition no (r:Rule) a b := r a b=false.
Definition enough := Badges.enough.
Definition encode := Badges.encode.
Definition reader := Badges.reader.
Definition observe := Badges.observe.
Definition smallCode := Badges.smallCode.

Definition same : Plan -> Plan -> Prop :=
  fun s v => allN (fun i => given (leN i 16) (eqN (label s i) (label v i)))
.

Definition sameUse : Plan -> Plan -> Prop :=
  fun s v => allN (fun a => given (ltN a 17) (eqN (uses s a) (uses v a)))
.

Definition atJoin : nat -> Prop :=
  fun t => both (leN 1 t) (ltN t 16)
.

Definition high : Plan -> Prop :=
  fun s => ltN 512 (price s)
.

Definition center : nat -> Prop :=
  fun t => either (eqN t 7) (eqN t 8)
.

Definition always : nat -> Prop :=
  fun t => allPlans (fun s => given (valid s) (given (high s) (fits (swap s t) 512)))
.

Definition works : nat -> Rule -> Prop :=
  fun t r => allPlans (fun s => given (valid s) (fits (decideWith s t r) 512))
.

Definition transitive : Rule -> Prop :=
  fun r => allN (fun x => allN (fun y => allN (fun z =>
    given (yes r x y) (given (yes r y z) (yes r x z)))))
.

Definition LayoutLaw : Prop :=
  allPlans (fun s => allN (fun n =>
    given (legal s) (iffP (fits s n) (leN (price s) n))))
.

Definition FlipLaw : Prop :=
  allN (fun n => both (sameUse base reverse)
    (both (iffP (fits base n) (leN 529 n))
          (iffP (fits reverse n) (leN 321 n))))
.

Definition UsageLaw : Prop :=
  allPlans (fun s => iffP (valid s) (sameUse s base))
.

Definition BoundLaw : Prop :=
  both (allPlans (fun s => both (leN 273 (price s)) (leN (price s) 529)))
    (both (valid base) (both (valid reverse) (both (valid low)
      (both (eqN (price base) 529) (both (eqN (price reverse) 321) (eqN (price low) 273))))))
.

Definition KeepLaw : Prop :=
  allPlans (fun s => allN (fun t => given (valid s) (given (atJoin t)
    (both (valid (swap s t)) (sameUse s (swap s t))))))
.

Definition PairLaw : Prop :=
  allN (fun i => allN (fun j => given (leN 1 i) (given (ltN i j) (given (leN j 16)
    (both (valid (changed i j))
      (both (iffP (fits (changed i j) 512) (deny (eqN i 15)))
        (given (eqN i 15) (eqN (price (changed i j)) 514))))))))
.

Definition AdjacentLaw : Prop :=
  allN (fun i => given (leN 1 i) (given (ltN i 15)
    (eqN (price (swap base i)) 512)))
.

Definition ClassLaw : Prop :=
  allPlans (fun s => allN (fun t => given (valid s) (given (atJoin t)
    (iffP (both (high s) (high (swap s t)))
      (both (deny (center t))
        (either (same s (patternAt t)) (same (swap s t) (patternAt t))))))))
.

Definition WitnessLaw : Prop :=
  allN (fun t => given (atJoin t) (given (deny (center t))
    (both (valid (patternAt t)) (both (high (patternAt t))
      (both (high (swap (patternAt t) t))
            (deny (same (patternAt t) (swap (patternAt t) t))))))))
.

Definition CenterLaw : Prop :=
  allN (fun t => given (atJoin t) (iffP (always t) (center t)))
.

Definition LocalLaw : Prop :=
  works 7 choice
.

Definition UniqueLaw : Prop :=
  allN (fun t => given (atJoin t)
    (iffP (someRule (fun r => works t r)) (eqN t 7)))
.

Definition SingleLaw : Prop :=
  allN (fun i => allUnary (fun r => deny (unary i r)))
.

Definition CycleLaw : Prop :=
  allRules (fun r => given (works 7 r)
    (both (yes r 3 1) (both (yes r 1 5) (both (yes r 5 3)
     (both (no r 1 3) (both (no r 5 1) (no r 3 5)))))))
.

Definition SortLaw : Prop :=
  allRules (fun r => given (transitive r) (deny (works 7 r)))
.

Definition ReducedLaw : Prop :=
  both (smallCode 10 encode) (works 7 (observe encode reader))
.

Definition CodeLaw : Prop :=
  allN (fun c => iffP (enough c) (leN 10 c))
.

Theorem layout_law : LayoutLaw.
Proof. exact Track.optimum. Qed.

Theorem flip_law : FlipLaw.
Proof.
  intro n. destruct Orders.endpoints as (a&b&_&x&y&_). split.
  - intros i l. exact (eq_sym (proj1 (Usage.counts _) b i l)).
  - unfold fits,base,reverse,iffP,both,leN.
    rewrite (Track.optimum _ n (Track.allowed _ a)),(Track.optimum _ n (Track.allowed _ b)),x,y. tauto.
Qed.

Theorem usage_law : UsageLaw.
Proof. exact Usage.counts. Qed.
Theorem bound_law : BoundLaw.
Proof. exact (conj Orders.span Orders.endpoints). Qed.
Theorem keep_law : KeepLaw.
Proof.
  intros s t V T. exact (conj (Edges.preserved s t T V) (Usage.unchanged s t V T)).
Qed.
Theorem pair_law : PairLaw.
Proof.
  intros i j L H U. exact (Descending.pairs i j (conj L H) U).
Qed.
Theorem adjacent_law : AdjacentLaw.
Proof. intros i L U. exact (Descending.adjacent i (conj L U)). Qed.
Theorem class_law : ClassLaw.
Proof. exact Orders.classification. Qed.
Theorem witness_law : WitnessLaw.
Proof.
  intros t T N. destruct (Orders.witness t T N) as [V [X Y]].
  exact (conj V (conj X (conj Y (Descending.distinct t T N)))).
Qed.
Theorem center_law : CenterLaw.
Proof. exact Orders.central. Qed.
Theorem local_law : LocalLaw.
Proof. exact LocalRule.ready. Qed.
Theorem unique_law : UniqueLaw.
Proof. exact LocalRule.unique. Qed.
Theorem single_law : SingleLaw.
Proof. exact LocalRule.not_single. Qed.
Theorem cycle_law : CycleLaw.
Proof. exact LocalRule.forced_cycle. Qed.
Theorem sort_law : SortLaw.
Proof.
  intros r H W. destruct (cycle_law r W) as (a&b&_&_&_&c).
  pose proof (H 3 1 5 a b) as e. unfold yes in e. unfold no in c. congruence.
Qed.

Theorem reduced_law : ReducedLaw.
Proof. exact (conj Badges.short Badges.ready). Qed.
Theorem code_law : CodeLaw.
Proof. exact Badges.minimum. Qed.
