From Stdlib Require Import Arith Bool Lia.
Require Import Fault Trio.

Definition ten s:=s=5 \/ s=7 \/ s=9 \/ s=11 \/ s=13 \/ s=15 \/ s=17 \/ s=19 \/ s=23 \/ s=90.
Definition target (row:bool)(s:nat) :=
 if row then s else if s=?90 then 2 else if s=?23 then 3 else s/2.
Definition lamp:Panel:=fun i s=>
 match i with
 | 0=>s mod 2=?1
 | 1=>s/2 mod 2=?1
 | 2=>s/4 mod 2=?1
 | 3=>s/8 mod 2=?1
 | 4=>s/16 mod 2=?1
 | 5=>s/32 mod 2=?1
 | 6=>s/64 mod 2=?1
 | _=>false
 end.
Ltac list10 h:=destruct h as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
Lemma distinct s u (x:ten s) (y:ten u)
 (a:lamp 1 s=lamp 1 u) (b:lamp 2 s=lamp 2 u)
 (c:lamp 3 s=lamp 3 u) (d:lamp 4 s=lamp 4 u) : s=u.
Proof.
 revert a b c d. list10 x;list10 y;vm_compute;intros;congruence.
Qed.
Lemma ordinary (g:Panel) i : legal g (g i).
Proof. exists i. left. auto. Qed.

Lemma upper t row : Win lamp (target row) (4*t+4) (start ten t).
Proof.
 refine (lead lamp (target row) ten _ (ordinary lamp 1) (fun r=>2*r+3) ltac:(intros;cbn;lia) _ t _ _ 0 0 _ _ _ _);
 try lia; try (intros i k h; destruct (lamp 1 i);destruct h;split;auto;lia).
 intros ans r m p cost ok.
 assert (frame:Trio lamp (target row) (fun s=>ten s /\ lamp 1 s=ans)
                         (lamp 2) (lamp 3) (lamp 4)).
 { constructor;try apply ordinary.
   - intros s [a _]. list10 a;vm_compute;intuition congruence.
   - intros s u [a h] [b l] A B C.
     rewrite (distinct _ _ a b (eq_trans h (eq_sym l)) A B C). reflexivity. }
 apply (triple _ _ _ m _ _ _ frame p 0 0 0 0 r);try lia.
 intros i k h. destruct (ok i k h) as [a [b c]].
 split;[auto|]. unfold loss. destruct (lamp 2 i),(lamp 3 i),(lamp 4 i);lia.
Qed.

Ltac choices :=
 intros q [i [u|u]];unfold spend;repeat rewrite u;destruct i as [|[|[|[|[|[|[|i]]]]]]];
 vm_compute;first [lia|congruence|intuition congruence].

Definition first (r:bool):Fan lamp (target r).
Proof.
 refine (@Build_Fan lamp (target r) 11 9 15 90 _ _ _);
 first [destruct r;vm_compute;congruence|choices].
Defined.
Definition second (r:bool):Fan lamp (target r).
Proof.
 refine (@Build_Fan lamp (target r) 19 17 23 90 _ _ _);
 first [destruct r;vm_compute;congruence|choices].
Defined.

Lemma lower t row : ~Win lamp (target row) (4*t+3) (start ten t).
Proof.
 assert (base:forall i,ten i->Pay (start ten t) i t 0).
 { intros i d k h. split;auto;lia. }
 assert (aa:Account (first row) t (start ten t) 0).
 { split;[apply base;cbn;unfold ten;tauto|]. exists 0,0,0.
   split;[apply base;cbn;unfold ten;tauto|].
   split;[apply base;cbn;unfold ten;tauto|].
   split;[apply base;cbn;unfold ten;tauto|].
   split;[left;destruct row;vm_compute;congruence|reflexivity]. }
 assert (bb:Account (second row) t (start ten t) 0).
 { split;[apply base;cbn;unfold ten;tauto|]. exists 0,0,0.
   split;[apply base;cbn;unfold ten;tauto|].
   split;[apply base;cbn;unfold ten;tauto|].
   split;[apply base;cbn;unfold ten;tauto|].
   split;[left;destruct row;vm_compute;congruence|reflexivity]. }
 replace (4*t+3) with (3*(t+1)+t) by lia.
 refine (fork _ _ _ _ t (3*(t+1)) _ _ _ aa bb _ _);try lia.
 - destruct row;vm_compute;congruence.
 - choices.
Qed.

(* The four names use indices in the order Reference, 000, 001, 101. *)
Definition four s:=s=0 \/ s=1 \/ s=2 \/ s=3.
Definition block:Panel:=fun i s=>
 match i with
 | 0=>0<?s
 | 1=>1<?s
 | 2=>2<?s
 | _=>false
 end.
Definition full s:=if (s=?0)||(s=?3) then 1 else 0.
Lemma blockUpper t : Win block full (3*t+2) (start four t).
Proof.
 refine (lead block full four _ (ordinary block 2) (fun r=>r+1) ltac:(intros;cbn;lia) _ t _ _ 0 0 _ _ _ _);
 try lia;try (intros i k h;destruct (block 2 i);destruct h;split;auto;lia).
 intros ans r m p cost ok.
 refine (lead block full (fun s=>four s /\ block 2 s=ans) _ (ordinary block 0)
   (fun _=>0) ltac:(intros;cbn;lia) _ r _ _ 0 0 _ _ _ _);try lia.
 - intros a h n w _ hw. apply stop.
   intros x y i j hx hy.
   destruct (hw x _ hx) as [[u b] [c _]]. destruct (hw y _ hy) as [[v d] [e _]].
   pose proof (eq_trans b (eq_sym d)) as one. pose proof (eq_trans c (eq_sym e)) as two.
   revert one two. destruct u as [->|[->|[->| ->]]];destruct v as [->|[->|[->| ->]]];
   vm_compute;intros;congruence.
 - intros s k h. destruct (ok s k h) as [a [b c]]. destruct (block 0 s). all:split;auto;lia.
Qed.
Definition leftBranch : Fan block full.
Proof.
 refine (@Build_Fan block full 2 0 3 2 _ _ _);first [vm_compute;congruence|choices].
Defined.
Lemma blockLower t : ~Win block full (3*t+1) (start four t).
Proof.
 assert (base:forall i,four i->Pay (start four t) i t 0).
 { intros i d k h. split;auto;lia. }
 assert (a:Account leftBranch t (start four t) (t+1)).
 { split;[apply base;cbn;unfold four;tauto|]. exists 0,0,(t+1).
   split;[apply base;cbn;unfold four;tauto|].
   split;[apply base;cbn;unfold four;tauto|].
   split;[intros k h;lia|]. split;[right;lia|lia]. }
 replace (3*t+1) with (2*t+1+t) by lia.
 intro w. pose proof (reserve _ t (2*t+1) _ _ w a). lia.
Qed.
