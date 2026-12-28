From Stdlib Require Import Arith Lia Bool List.
Require Import FirstOffer TwoTurns Codes.
Import ListNotations.

Definition capacity n:=if n<?2 then 1 else price n.
Definition answer h i:=
 if in_dec Nat.eq_dec i h then
   match h with []=>false | j::_=>Nat.eqb j i end
 else true.
Definition view n q:=decode n(q mod price n).
Definition monitor n:Machine:=
 {| start:=0;step:=fun q i=>encode n(i::view n q);charge:=fun q i=>answer(view n q)i |}.

Theorem online n h (v:valid n h):after(monitor n)h=encode n h.
Proof.
 induction h as [|i t ih];[reflexivity|].
 assert(vt:valid n t)by(intros j hj;apply v;right;assumption).
 cbn [after]. rewrite(ih vt).
 change(encode n(i::decode n(encode n t mod price n))=encode n(i::t)).
 rewrite Nat.mod_small by now apply fits_code.
 symmetry. eapply same_code;[exact v|].
 split;[reflexivity|]. intros j hj. cbn [In].
 now rewrite(proj2(decode_code _ _ vt)j hj).
Qed.
Lemma match_answer h i:answer h i=true<->pass h i.
Proof.
 unfold answer,pass. destruct(in_dec Nat.eq_dec i h)as [old|fresh].
 - destruct h as [|j t];[contradiction|]. rewrite Nat.eqb_eq. cbn in *. intuition congruence.
 - tauto.
Qed.
Theorem watch n m (room:price n<=m):bounded n m (monitor n) /\ correct n (monitor n).
Proof.
 split.
 - split.
   + change(0<m). unfold price in room. lia.
   + intros q i _ hi. assert(w:valid n (view n q)).
     { apply word_valid. apply Nat.mod_upper_bound. unfold price. lia. }
     exact(Nat.lt_le_trans _ _ _ (fits_code _ _ (valid_cons _ _ _ hi w)) room).
 - intros h v _ i hi. rewrite(online n h v).
   change(answer(decode n(encode n h mod price n))i=true<->pass h i).
   rewrite Nat.mod_small by now apply fits_code.
   rewrite match_answer. destruct(decode_code _ _ v)as [head mem].
   unfold pass. now rewrite head,(mem _ hi).
Qed.

Theorem enough n m (room:price n<=m):solves n m.
Proof. exists(monitor n). exact(watch n m room). Qed.
Theorem small n m (tiny:n<2)(room:1<=m):solves n m.
Proof.
 exists {|start:=0;step:=fun _ _=>0;charge:=fun _ _=>true|}. split.
 - split;[exact room|intros;exact room].
 - intros h v _ i hi. split;[intro|reflexivity].
   destruct h as [|j t];[left;cbn;tauto|].
   specialize(v j(or_introl eq_refl)). right. cbn. f_equal. lia.
Qed.
Theorem need n m (hn:2<=n)(has:solves n m):price n<=m.
Proof.
 destruct has as [L [fit ok]]. apply(fit_count _ _ (fun q=>after L(decode n q))).
 - intros q h. exact(fits_after _ _ _ fit _ (proj1(word_valid _ _ h))).
 - intros a b ha hb eq. destruct(word_valid _ _ ha)as [va aa].
   destruct(word_valid _ _ hb)as [vb ab].
   pose proof(proj1(recover _ _ _ hn va vb)(compare _ _ _ _ ok va vb aa ab eq))as matchView.
   pose proof(same_code _ _ _ va matchView)as codes.
   now rewrite (code_decode _ _ ha),(code_decode _ _ hb) in codes.
Qed.
Theorem exactPrice n m:solves n m<->capacity n<=m.
Proof.
 unfold capacity. destruct(Nat.ltb_spec0 n 2)as [hn|hn].
 - split;[intros [L [[a _] _]];lia|now apply small].
 - split;[exact(need n m ltac:(lia))|apply enough].
Qed.

Theorem probe:pass [1;0] 0<->pass [2;0] 0.
Proof. unfold pass;cbn;intuition congruence. Qed.
Theorem separate:~two 3 [1;0] [2;0].
Proof.
 intro a. pose proof(proj2(a 1 ltac:(lia))(or_intror eq_refl)2 ltac:(lia))as bad.
 unfold pass in bad. cbn in bad. intuition congruence.
Qed.
