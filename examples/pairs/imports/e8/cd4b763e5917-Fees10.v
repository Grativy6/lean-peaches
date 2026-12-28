From Stdlib Require Import Arith Bool List Lia.
Require Import CutMenus Score10 Prune10 Scale10 Couple10 Advice10.
Import ListNotations.

Definition single q a :=
  let l:=seq 0 q in existsb (fun c=>existsb (fun r=>
    if stepR q a c r then existsb (fun s=>existsb (fun b=>
       triple q [0;a;c;r;s;b] c (a+r) (b+s)) l) l else false) l) l.

Definition opposite q a :=
  let l:=seq 0 q in existsb (fun c=>existsb (fun r=>
    if stepR q a c r then existsb (fun s=>
      if stepS q a c r s then existsb (fun b=>
        if stepB q a c r s b then existsb (fun d=>
          stepD q a c r s b d) l else false) l else false) l else false) l) l.

Lemma first_test q w : passes q w 2 -> w 1=0 ->
    trio q [0;w 2;w 8;w 7;w 5;w 4;w 6] (w 8) (w 2+w 7) (w 4+w 5).
Proof.
  intros p e. pose proof (stage _ _ _ _ p (first_mem _ e)) as h.
  cbn [amount] in h. rewrite e in h. exact h.
Qed.

Lemma first_visible q w : passes q w 2 -> w 1=0 -> (forall k,w k<q) -> single q (w 2)=true.
Proof.
  intros p e bound. destruct (first_test _ _ p e) as [a [b c]].
  assert (m:forall k,In (w k) (seq 0 q)).
  { intro k. specialize (bound k). apply in_seq;lia. }
  set (l:=[0;w 2;w 8;w 7;w 5;w 4;w 6]).
  assert (x:incl [0;w 2;w 8;w 7] l) by (unfold l,incl;cbn [In];tauto).
  assert (y:incl [0;w 2;w 8;w 7;w 5;w 4] l) by (unfold l,incl;cbn [In];tauto).
  unfold single. cbn zeta. apply existsb_exists. exists (w 8). split;[apply m|].
  apply existsb_exists. exists (w 7). split;[apply m|].
  assert (r:stepR q (w 2) (w 8) (w 7)=true) by (apply pair_ok;exact (restrict _ _ _ _ _ a x)).
  rewrite r. apply existsb_exists. exists (w 5). split;[apply m|].
  apply existsb_exists. exists (w 4). split;[apply m|]. apply triple_ok.
  exact (conj (restrict _ _ _ _ _ a y) (conj (restrict _ _ _ _ _ b y) (restrict _ _ _ _ _ c y))).
Qed.

Lemma double_visible q w : passes q w 2 -> passes q w 8 -> w 1=0 -> (forall k,w k<q) ->
   opposite q (w 2)=true.
Proof.
  intros p h e bound. pose proof (stage _ _ _ _ h (first_mem _ e)) as z.
  cbn [amount] in z. rewrite e in z.
  destruct (survives q (w 2) (w 4) (w 8) (w 6) (w 7) (w 5)
    (conj (first_test _ _ p e) z)) as [a [b [c d]]].
  assert (m:forall k,In (w k) (seq 0 q)).
  { intro k. specialize (bound k). apply in_seq;lia. }
  unfold opposite. cbn zeta. apply existsb_exists. exists (w 8). split;[apply m|].
  apply existsb_exists. exists (w 7). split;[apply m|]. rewrite a.
  apply existsb_exists. exists (w 5). split;[apply m|]. rewrite b.
  apply existsb_exists. exists (w 4). split;[apply m|]. rewrite c.
  apply existsb_exists. exists (w 6). split;[apply m|]. exact d.
Qed.

Definition test f q := existsb (f q) (pivots q).
Lemma no_one : existsb (test single) (seq 0 12)=false.
Proof. vm_compute;reflexivity. Qed.
Lemma no_pair : existsb (test opposite) (seq 0 15)=false.
Proof. vm_compute;reflexivity. Qed.
Lemma excludes f n q a : existsb (test f) (seq 0 n)=false -> In a (pivots q) ->
   f q a=true -> n<=q.
Proof.
  intros h m ok. destruct (le_dec n q) as [l|l];[assumption|].
  exfalso. apply Bool.not_true_iff_false in h. apply h. apply existsb_exists.
  exists q. split;[apply in_seq;lia|]. apply existsb_exists. now exists a.
Qed.

Theorem pair_price u : budget flag u <-> 15<=u.
Proof.
  split.
  - intros [q [p [h [g ok]]]]. destruct (le_dec 15 u) as [l|l];[assumption|].
    assert (a:passes q (g 1) 2) by (exact (needed_phase _ _ _ ok 2 (or_introl eq_refl))).
    assert (b:passes q (g 1) 8) by (exact (needed_phase _ _ _ ok 8 ltac:(unfold phase;lia))).
    destruct (normalize _ _ p ltac:(lia) a) as [f [m [e [v bound]]]].
    pose proof (excludes _ _ _ _ no_pair v (double_visible q f (m _ a) (m _ b) e bound)). lia.
  - intro h. exists 15. split;[lia|]. split;[assumption|]. exists informed. exact one_hint.
Qed.

Theorem full_price u : budget reveal u <-> 12<=u.
Proof.
  split.
  - intros [q [p [h [g ok]]]]. destruct (le_dec 12 u) as [l|l];[assumption|].
    pose proof (needed_phase _ _ _ ok 2 (or_introl eq_refl)) as a.
    destruct (normalize _ _ p ltac:(lia) a) as [f [m [e [v bound]]]].
    pose proof (excludes _ _ _ _ no_one v (first_visible q f (m _ a) e bound)). lia.
  - intro h. exists 12. split;[lia|]. split;[assumption|]. exists precise. exact full_hint.
Qed.
