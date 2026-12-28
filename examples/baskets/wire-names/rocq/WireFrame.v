From Stdlib Require Import List NArith Bool PeanoNat Lia Permutation.
Import ListNotations.
Open Scope nat_scope.

Definition Seq := list nat.
Fixpoint picks (k:nat)(xs:Seq):list Seq:=
 match k,xs with
 | 0,_=>[[]]
 | S _,[]=>[]
 | S j,a::s=>map (cons a) (picks j s)++picks k s
 end.

Theorem enumerates (xs:Seq)(p:nat->bool) :
  In (filter p xs) (picks (length (filter p xs)) xs).
Proof.
 induction xs as [|a xs ih]; [now left|].
 cbn [filter]. destruct (p a).
 - cbn [length picks]. apply in_or_app. left. now apply in_map.
 - destruct (filter p xs) as [|b bs];[now left|].
   cbn [length picks]. apply in_or_app. now right.
Qed.

Fixpoint cut (i:nat) (s:Seq) : Seq :=
 match s with
 | []=>[]
 | a::ts=>if i=?a then ts else a::cut i ts
 end.

Lemma pull (i:nat)(s:Seq) (h:In i s) : Permutation s (i::cut i s).
Proof.
 induction s as [|a ts ih]; [contradiction|].
 cbn [cut]. destruct (Nat.eqb_spec i a) as [-> |ne]; [apply Permutation_refl|].
 destruct h as [e|h]; [congruence|].
 eapply Permutation_trans. apply perm_skip. exact (ih h). apply perm_swap.
Qed.

Fixpoint orders (k:nat)(s:Seq) : list Seq :=
 match k with
 | 0=>[[]]
 | S j=>flat_map (fun a=> map (cons a) (orders j (cut a s))) s
 end.
Theorem enumerates_orders (u v:Seq) (h:Permutation u v) : In u (orders (length u) v).
Proof.
 revert v h. induction u as [|x xs ih];intros v h;[now left|].
 cbn [length orders]. apply in_flat_map.
 assert (m:In x v) by (eapply Permutation_in;[exact h|now left]).
 exists x. split;[assumption|]. apply in_map. apply ih.
 apply Permutation_cons_inv with (a:=x). exact (Permutation_trans h (pull _ _ m)).
Qed.

Definition occurs (s:Seq)(i:nat) := existsb (Nat.eqb i) s.
Lemma present (s:Seq)(i:nat) : occurs s i=true <-> In i s.
Proof.
 unfold occurs. rewrite existsb_exists. split.
 - intros [y [a b]]. apply Nat.eqb_eq in b. now subst.
 - intro a. exists i. split;[exact a|apply Nat.eqb_refl].
Qed.
Fixpoint perm (u v:Seq) : bool :=
 match u with
 | []=>match v with []=>true|_=>false end
 | a::l=>occurs v a && perm l (cut a v)
 end.
Theorem perm_law (u v:Seq) : perm u v=true <-> Permutation u v.
Proof.
 revert v. induction u as [|x xs ih]; intro v.
 - destruct v; [split; intro;constructor|split;[discriminate|intro h;apply Permutation_nil in h;discriminate]].
 - cbn [perm]. rewrite andb_true_iff,present,ih. split.
   + intros [m g]. eapply Permutation_trans; [apply perm_skip;exact g|].
     apply Permutation_sym. exact (pull _ _ m).
   + intro h. assert (m:In x v) by (eapply Permutation_in;[exact h|now left]).
     split;[assumption|]. apply Permutation_cons_inv with (a:=x).
     exact (Permutation_trans h (pull _ _ m)).
Qed.
Definition trim (n:nat) (s:Seq) :=filter (occurs s) (seq 0 n).
Theorem sorted_law (s:Seq)(n:nat) (h:NoDup s) (p:forall i, In i s -> i<n) :
    Permutation s (trim n s).
Proof.
 apply NoDup_Permutation;[assumption|apply NoDup_filter;apply seq_NoDup|].
 intro x. unfold trim. rewrite filter_In,present,in_seq. split; [intro m;split;[specialize(p x m);lia|auto]|tauto].
Qed.

Definition bit (m i:nat):=(m / 2^i) mod 2.
Definition seen (s:Seq)(i:nat):=length (filter (fun m=>bit m i =? 1) s).
Definition rowcode (p:Seq)(m:nat):= fold_right (fun i x=>bit m i+2*x) 0 p.
Definition Fits (k:nat)(s:Seq) :=
  length s=11 /\ NoDup s /\ (forall m, In m s -> m<2^k) /\ (forall j, j<k -> seen s j=5).
Definition Rigid (k:nat)(s:Seq) :=
  forall p:Seq, Permutation p (seq 0 k) -> Permutation (map (rowcode p) s) s ->
    forall m,In m s -> rowcode p m=m.

Theorem volume_bound (s:Seq)(n:nat)(l:length s=11)(h:NoDup s)(p:forall i,In i s -> i<n) : 11<=n.
Proof.
 assert (g:incl s (seq 0 n)) by (intros i m;apply in_seq;specialize(p i m);lia).
 pose proof (NoDup_incl_length h g) as r. rewrite length_seq,l in r. exact r.
Qed.

Theorem named_lower (k:nat)(s:Seq) (h:Fits k s) : 4<=k.
Proof.
 destruct h as [l [d [b _]]]. pose proof (volume_bound _ _ l d b) as e.
 destruct k as [|[|[|[|k]]]];cbn in e;lia.
Qed.

Theorem sum_perm (s t:Seq)(p:Permutation s t) : list_sum s = list_sum t.
Proof. now apply Permutation_list_sum. Qed.

Definition Tallies (k:nat) (s:Seq) :=
  length s=11 /\ NoDup s /\ (forall m, In m s -> m<k+1) /\ list_sum s=5*k.
Theorem counts_lower (k:nat)(s:Seq) (h:Tallies k s) : 11<=k.
Proof.
 destruct h as [l [d [p bill]]]. pose proof (volume_bound _ _ l d p) as a.
 destruct (Nat.leb_spec0 11 k);[assumption|]. assert (k=10) by lia. subst k.
 assert (e:Permutation s (seq 0 11)).
 { apply NoDup_Permutation_bis; [assumption|rewrite length_seq;lia|].
   intros i h. apply in_seq. specialize(p i h). lia. }
 rewrite (sum_perm _ _ e) in bill. discriminate.
Qed.
