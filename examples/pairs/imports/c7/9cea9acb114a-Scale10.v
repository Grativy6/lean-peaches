From Stdlib Require Import List Arith Bool Lia.
Require Import CutMenus Score10 Prune10.
Open Scope bool_scope.

Definition moved q u k (w:nat->nat) i := ((w i+k)*u) mod q.

Lemma add_cancel a b c q : (a+c) mod q=(b+c) mod q -> a mod q=b mod q.
Proof.
  intro h. pose proof (Nat.Div0.div_mod (a+c) q).
  pose proof (Nat.Div0.div_mod (b+c) q).
  assert (e:a+((b+c)/q)*q=b+((a+c)/q)*q) by nia.
  pose proof (f_equal (fun t=>t mod q) e) as v. cbn beta in v. now rewrite !Nat.Div0.mod_add in v.
Qed.
Lemma scaled q u v k w i j x : (u*v) mod q=1 mod q ->
   ((moved q u k w i + moved q u k w j + moved q u k w x)*v) mod q =
     (w i+w j+w x+3*k) mod q.
Proof.
  intro a. unfold moved.
  rewrite <-Nat.Div0.mul_mod_idemp_l, Nat.Div0.add_mod_idemp_r.
  rewrite <-(Nat.Div0.add_mod_idemp_l (((w i+k)*u) mod q+ ((w j+k)*u) mod q)).
  rewrite (Nat.Div0.add_mod_idemp_l ((w i+k)*u)), Nat.Div0.add_mod_idemp_r,
     Nat.Div0.add_mod_idemp_l,Nat.Div0.mul_mod_idemp_l.
  rewrite <- !Nat.mul_add_distr_r, <-Nat.mul_assoc.
  rewrite <-Nat.Div0.mul_mod_idemp_r,a,Nat.Div0.mul_mod_idemp_r,Nat.mul_1_r.
  f_equal;lia.
Qed.
Lemma transferred q u v k w h i x : (u*v) mod q=1 mod q ->
   ((amount (moved q u k w) h i+moved q u k w x)*v) mod q=
       (amount w h i+w x+3*k) mod q.
Proof. destruct i;apply scaled. Qed.

Definition passes q w h := forall i j x y,x<10 -> y<10 ->
  (amount w h i+w x) mod q=(amount w h j+w y) mod q -> i=j.
Lemma scale_keeps q u v k w h : passes q w h -> (u*v) mod q=1 mod q -> passes q (moved q u k w) h.
Proof.
  intros ok a i j x y l r e.
  apply (ok i j x y l r), (add_cancel _ _ (3*k)).
  rewrite <-(transferred _ _ _ k w h i x a),<-(transferred _ _ _ k w h j y a).
  now rewrite <-Nat.Div0.mul_mod_idemp_l,e,Nat.Div0.mul_mod_idemp_l.
Qed.

Definition adjust q x :=
  (x=?0) || existsb (fun u => (q mod ((x*u) mod q)=?0) &&
     existsb (fun v=>(u*v) mod q=?1 mod q) (seq 0 q)) (seq 0 q).
Lemma all_adjust : forallb (fun q=>forallb (adjust q) (seq 0 q)) (seq 0 20)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma normalize q w : 0<q -> q<20 -> passes q w 2 ->
    exists f,(forall h,passes q w h -> passes q f h) /\ f 1=0 /\ In (f 2) (pivots q) /\ forall i, f i<q.
Proof.
  intros pos l ok. set (k:=q-w 1 mod q).
  assert (zero:(w 1+k) mod q=0).
  { rewrite <-Nat.Div0.add_mod_idemp_l. unfold k.
    pose proof (Nat.mod_upper_bound (w 1) q ltac:(lia)).
    replace (w 1 mod q + (q-w 1 mod q)) with q by lia. apply Nat.Div0.mod_same. }
  assert (ne:(w 2+k) mod q<>0).
  { intro t.
    assert (e:w 1 mod q=w 2 mod q) by (apply (add_cancel _ _ k);congruence).
    assert (r:(w 1+w 8+w 7) mod q=(w 2+w 7+w 8) mod q).
    { replace (w 2+w 7+w 8) with (w 2+w 8+w 7) by lia.
      rewrite <- !Nat.add_assoc. now rewrite <-(Nat.Div0.add_mod_idemp_l (w 1)),e,Nat.Div0.add_mod_idemp_l. }
    discriminate (ok A B 7 8 ltac:(lia) ltac:(lia) r). }
  pose proof (proj1 (forallb_forall _ _) all_adjust q (proj2 (in_seq 20 0 q) ltac:(lia))) as u.
  set (x:=(w 2+k) mod q).
  assert (x<q) by (unfold x;apply Nat.mod_upper_bound;lia).
  pose proof (proj1 (forallb_forall _ _) u x (proj2 (in_seq q 0 x) ltac:(lia))) as z.
  unfold adjust in z. apply orb_true_iff in z. destruct z as [m|m].
  - apply Nat.eqb_eq in m. contradiction.
  - apply existsb_exists in m. destruct m as [a [_ b]]. apply andb_true_iff in b.
    destruct b as [h b]. apply existsb_exists in b. destruct b as [v [_ y]].
    apply Nat.eqb_eq in y. exists (moved q a k w). split;[exact (fun h p=>scale_keeps q a v k w h p y)|].
    unfold moved. split.
    + rewrite <-Nat.Div0.mul_mod_idemp_l,zero,Nat.mul_0_l,Nat.Div0.mod_0_l. reflexivity.
    + split.
      * apply filter_In. split;[apply in_seq;pose proof (Nat.mod_upper_bound ((w 2+k)*a) q ltac:(lia));lia|].
        unfold x in h. now rewrite Nat.Div0.mul_mod_idemp_l in h.
      * intro i. apply Nat.mod_upper_bound;lia.
Qed.

Lemma normal q w : 0<q -> q<20 -> safe q w ->
    exists f,safe q f /\ f 1=0 /\ In (f 2) (pivots q) /\ forall i, f i<q.
Proof.
  intros p l ok. destruct (normalize q w p l (ok 2 (or_introl eq_refl))) as [f [m u]].
  exists f. split;[exact (fun h t=>m h (ok h t))|exact u].
Qed.
