(* Compare two readings of the seventh sample after a translation.
   All arithmetic below is in ordinary integers. *)
From Stdlib Require Import ZArith Lia Arith.
Open Scope Z_scope.

Definition span (r:nat) := 2^Z.of_nat r.
Definition scale m := span (m-2).
Definition offset m u := 201601*Z.of_nat u+339113*scale m.
Definition small m u := 15*Z.of_nat u<scale m.
Definition paid (r:nat) z := (span r | 449*(z*z)+15*(201601*201601)).
Definition tested m u r := small m u /\ paid r (offset m u).
Definition index m := (m+(m-4))%nat.
Definition deep m := (28<=m)%nat /\ exists u, Nat.Odd u /\ small m u /\
   (449*(offset m u)^2+15*201601^2) mod span (index m)=0.

Lemma pos m : 0<span m.
Proof. unfold span. apply Z.pow_pos_nonneg;lia. Qed.
Lemma step m : span (S m)=2*span m.
Proof. unfold span. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. easy. Qed.
Lemma shift m e : span (m+e)=span m*span e.
Proof. unfold span. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. easy. Qed.
Lemma contains m n : (m<=n)%nat -> (span m|span n).
Proof.
  intro L. replace n with (m+(n-m))%nat by lia. rewrite shift. apply Z.divide_factor_l.
Qed.
Lemma shorter r s x : (r<=s)%nat -> paid s x -> paid r x.
Proof. intros E. apply Z.divide_trans. now apply contains. Qed.
Lemma accept m : deep m <-> (28<=m)%nat /\ exists u, Nat.Odd u /\ tested m u (index m).
Proof.
  unfold deep,tested,paid. assert (P:span (index m)<>0) by (pose proof (pos (index m));lia).
  split;intros [H [u [J [L U]]]].
  all:split;[easy|];exists u;split;[easy|];split;[easy|].
  - apply (proj1 (Z.mod_divide _ _ P)) in U.
    rewrite !Z.pow_2_r in U. exact U.
  - apply (proj2 (Z.mod_divide _ _ P)). rewrite !Z.pow_2_r. exact U.
Qed.

(* A factor of the form 2c+1 costs no binary place. *)
Lemma odd_unit d c y : (span d | (2*c+1)*y) -> (span d | y).
Proof.
  revert y. induction d;intros y [r R].
  - exists y. change (y=y*1). ring.
  - rewrite step in R. set (z:=r*span d-c*y).
    assert (Y:y=2*z) by (unfold z;nia).
    assert (D:(span d|(2*c+1)*z)) by (exists r;nia).
    rewrite Y,step. destruct (IHd z D) as [t ->]. exists t. ring.
Qed.

Lemma odd_input r x : paid (S r) x -> exists j,x=2*j+1.
Proof.
  intro T. destruct (shorter 1 (S r) x ltac:(lia) T) as [a E].
  change (449*(x*x)+15*(201601*201601) = a*2) in E.
  pose proof (Z.div_mod x 2 ltac:(lia)) as H.
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)).
  exists (x/2). destruct (Z.eq_dec (x mod 2) 0).
  - rewrite H in E. rewrite e,Z.add_0_r in E. ring_simplify in E. lia.
  - lia.
Qed.

Lemma split_odd x y : (exists u,x=2*u+1) -> (exists v,y=2*v+1) ->
    (exists c,y-x=2*(2*c+1)) \/ (exists c,y+x=2*(2*c+1)).
Proof.
  intros [u ->] [v ->]. pose proof (Z.div_mod (v-u) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (v-u) 2 ltac:(lia)).
  destruct (Z.eq_dec ((v-u) mod 2) 0).
  - right. exists ((v-u)/2+u);lia.
  - left. exists ((v-u)/2);lia.
Qed.
Lemma release h c y : (span (S h) | 2*(2*c+1)*y) -> (span h | y).
Proof.
  rewrite step. intros [q Q]. apply (odd_unit h c). exists q.
  apply (proj1 (Z.mul_cancel_l _ _ 2 ltac:(lia))). rewrite Z.mul_assoc,Q. ring.
Qed.
Lemma apart h x y : 0<x -> x<y -> x+y<span h ->
   paid (S h) x -> paid (S h) y -> False.
Proof.
  intros X L P A B. pose proof (Z.divide_sub_r _ _ _ B A) as D.
  replace (449*(y*y)+15*(201601*201601)-(449*(x*x)+15*(201601*201601)))
    with ((2*224+1)*((y-x)*(y+x))) in D by ring.
  apply odd_unit in D.
  destruct (split_odd _ _ (odd_input _ _ A) (odd_input _ _ B)) as [[c E]|[c E]].
  - rewrite E in D. apply release in D.
    pose proof (Z.divide_pos_le _ (y+x) ltac:(lia) D);lia.
  - rewrite Z.mul_comm,E in D. apply release in D.
    pose proof (Z.divide_pos_le _ (y-x) ltac:(lia) D);lia.
Qed.
Lemma slide h y z : paid (S h) y -> y=z+5*span (S h) -> paid (S h) z.
Proof.
  intros [c H] Y. exists (c - 449*5*(y+z)).
  replace ((c-449*5*(y+z))*span (S h)) with (c*span (S h)-449*5*(y+z)*span (S h)) by ring.
  rewrite <-H,Y. ring.
Qed.

Lemma budget m : 0<scale m.
Proof. apply pos. Qed.
Lemma box m u : small m u -> 339113*scale m<=offset m u<352554*scale m.
Proof. unfold small,offset. pose proof (budget m);lia. Qed.
Lemma grow m n r : (2<=m)%nat -> (m+r<=n)%nat -> span r*scale m<=scale n.
Proof.
  intros M L. unfold scale. rewrite <-shift. apply Z.divide_pos_le;[apply pos|].
  apply contains;lia.
Qed.
Lemma wide m n u v d : (28<=m<n)%nat ->
   tested m u d -> tested n v d -> (d<=n+18)%nat.
Proof.
  intros M [U A] [V B].
  destruct (le_dec d (n+18)) as [L|L];[exact L|exfalso].
  pose proof (box _ _ U) as X. pose proof (box _ _ V) as Y.
  pose proof (budget m) as P. pose proof (grow m n 1 ltac:(lia) ltac:(lia)) as G.
  change (2*scale m<=scale n) in G.
  assert (H:span (n+18)=1048576*scale n).
  { replace (n+18)%nat with (20+(n-2))%nat by lia. rewrite shift. reflexivity. }
  apply (apart (n+18) (offset m u) (offset n v));[lia|lia|rewrite H;lia| |];
     apply (shorter _ d);try lia;assumption.
Qed.

(* The later address spans [339113,352554) units of scale n.
   Remove 327680 units, a multiple of 2^(n+14). *)
Theorem short m n u v d : (28<=m)%nat -> (m+6<=n)%nat ->
   tested m u d -> tested n v d -> (d<=n+13)%nat.
Proof.
  intros M L [U A] [V B].
  destruct (le_dec d (n+13)) as [J|J];[exact J|exfalso].
  pose proof (box _ _ U) as X. pose proof (box _ _ V) as Y.
  pose proof (budget m) as P. pose proof (grow m n 6 ltac:(lia) L) as G.
  change (64*scale m<=scale n) in G.
  assert (H:span (n+13)=32768*scale n).
  { replace (n+13)%nat with (15+(n-2))%nat by lia. rewrite shift. reflexivity. }
  apply (apart (n+13) (offset m u) (offset n v-327680*scale n)).
  - lia.
  - lia.
  - rewrite H;lia.
  - apply (shorter _ d);[lia|exact A].
  - apply (slide _ (offset n v));[apply (shorter _ d);[lia|exact B]|].
    rewrite step,H;lia.
Qed.

Lemma same_index m n : (m<=n)%nat -> deep m -> deep n ->
   (28<=m)%nat /\ exists u v, tested m u (index m) /\ tested n v (index m).
Proof.
  rewrite !accept. intros L [E [u [_ U]]] [_ [v [_ [F V]]]].
  split;[easy|]. exists u,v. split;[exact U|].
  split;[exact F|]. apply (shorter _ (index n));[unfold index;lia|exact V].
Qed.
Lemma original m n : deep m -> deep n -> (m<n)%nat -> (2*m<=n+22)%nat.
Proof.
  intros A B L. destruct (same_index m n ltac:(lia) A B) as [E [u [v [U V]]]].
  pose proof (wide m n u v _ ltac:(lia) U V) as H. unfold index in H;lia.
Qed.
Theorem tighten m n : deep m -> deep n -> (m<n)%nat -> (2*m<=n+17)%nat.
Proof.
  intros A B L. pose proof (original _ _ A B L) as H.
  destruct (same_index m n ltac:(lia) A B) as [E [u [v [U V]]]].
  pose proof (short m n u v _ E ltac:(lia) U V) as R. unfold index in R;lia.
Qed.

Theorem sequence (f:nat->nat) (t:nat) :
  (forall i, (i<=t)%nat -> deep (f i)) ->
  (forall i, (i<t)%nat -> (f i<f (S i))%nat) ->
  (17+11*2^t<=f t)%nat.
Proof.
  induction t;intros H G.
  - destruct (H 0%nat ltac:(lia)) as [A B]. exact A.
  - pose proof (IHt ltac:(intros;apply H;lia) ltac:(intros;apply G;lia)).
    pose proof (tighten _ _ (H t ltac:(lia)) (H (S t) ltac:(lia)) (G t ltac:(lia))).
    rewrite Nat.pow_succ_r by lia. lia.
Qed.
