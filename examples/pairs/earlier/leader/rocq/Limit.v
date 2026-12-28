From Stdlib Require Import Arith Bool Lia.
Require Import Draw Price Capacity.
Definition count c n u := Capacity.tally c (fun x=>x=?u) n.
Definition below c n u := Capacity.tally c (fun x=>x<?u) n.
Definition bounded n d c := forall u, count c n u<=d.
Definition lone n (c:Code) i := forall j,j<n -> c j=c i -> j=i.

Lemma once c n u : (forall i j,i<j -> j<n -> c i=u -> c j=u -> False) ->
 count c n u<=1.
Proof.
 unfold count. induction n; [cbn;lia|intro H]. cbn [Capacity.tally].
 destruct (Nat.eqb_spec (c n) u) as [E|D].
 - assert (none:forall m,m<=n -> Capacity.tally c (fun x=>x=?u) m=0).
   { induction m;[reflexivity|intro L]. cbn [Capacity.tally].
     destruct (Nat.eqb_spec (c m) u); [exfalso; eapply H;eauto|apply IHm;lia]. }
   rewrite none by lia;lia.
 - apply IHn. intros i j I J. apply H;lia.
Qed.
Theorem ballot_capacity n h c : 0<h -> tight n h c -> bounded n (width n h) c.
Proof.
 intros P S u. set (d:=width n h).
 set (code:=fun i=>if c i=?u then slot n h c i else d).
 assert (one:forall z,z<d -> count code n z<=1).
 { intros z Z. apply once. intros i j L J A B.
   unfold code in A,B. destruct (Nat.eqb_spec (c i) u),(Nat.eqb_spec (c j) u);try lia.
   apply (slot_ne n h c i j S L J ltac:(lia)). lia. }
 assert (top:forall m,m<=d -> below code n m<=m).
 { unfold below. induction m;[rewrite Capacity.tally_zero;lia|].
   intro L. rewrite Capacity.tally_step. pose proof (one m L) as Y;unfold count in Y;specialize (IHm ltac:(lia));lia. }
 assert (E:forall m,m<=n -> count c m u=below code m d).
 { unfold count,below. induction m; [reflexivity|]. intro L.
   cbn [Capacity.tally]. rewrite IHm by lia.
   assert (slot n h c m<d) by (apply slot_lt;auto).
   unfold code. destruct (Nat.eqb_spec (c m) u);[destruct (Nat.ltb_spec (slot n h c m) d)|destruct (Nat.ltb_spec d d)];try lia;auto. }
 rewrite E by auto. apply top;auto.
Qed.
Theorem seat_capacity n h c : 0<h -> h<=n -> apart n h c -> bounded n (n/h) c.
Proof. intros P L S u. apply (Capacity.symbol_bound _ n h S);lia. Qed.

Lemma holes n d m u v c : small n m c -> bounded n d c -> u<m -> v<m ->
 u<>v -> count c n u<=1 -> count c n v<=1 -> n+(d-1)+(d-1)<=m*d.
Proof.
 intros F C A B D X Y.
 assert (H:forall s, below c n s+(if u<?s then d-1 else 0)+(if v<?s then d-1 else 0)<=s*d).
 { unfold below. induction s as [|s IH].
   - rewrite Capacity.tally_zero. destruct (Nat.ltb_spec u 0),(Nat.ltb_spec v 0);lia.
   - rewrite Capacity.tally_step,Nat.mul_succ_l. pose proof (C s) as Z. unfold count in Z,X,Y.
     destruct (Nat.ltb_spec u s),(Nat.ltb_spec u (S s)),(Nat.ltb_spec v s),(Nat.ltb_spec v (S s));try lia.
     all: first [assert (u=s) by lia;subst u|assert (v=s) by lia;subst v];lia. }
 specialize (H m). unfold below in H. rewrite (Capacity.tally_all c n m F) in H.
 destruct (Nat.ltb_spec u m),(Nat.ltb_spec v m);lia.
Qed.
