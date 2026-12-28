From Stdlib Require Import List Arith Bool Lia Permutation.
Require Import Covers16 CutBounds.
Import ListNotations.

Definition extras xs := filter spare xs.
Lemma split_cost x : flag spare x=L x+H x.
Proof.
  pose proof (bounded x) as h. unfold used,L,H,flag,spare in *.
  destruct (loX x),(hiX x);cbn;lia.
Qed.

Lemma extra_length xs : length (extras xs)=bill L xs+bill H xs.
Proof.
  unfold extras. rewrite <-length_filter. induction xs as [|x s ih];cbn [bill];[lia|].
  rewrite split_cost;lia.
Qed.

Lemma one_port x y (p:nat->nat) : on x y*p x=on x y*p y.
Proof. unfold on. destruct (Nat.eqb_spec x y);[subst;reflexivity|lia]. Qed.
Lemma port_cost x p : used x=1 ->
   p x=on 1 x*p 1+on 16 x*p 16+on 49 x*p 49+on 64 x*p 64+on 32 x*p 32+on 33 x*p 33+on 48 x*p 48+on 17 x*p 17+flag spare x*p x.
Proof.
  intro h. rewrite !one_port, split_cost. rewrite <-!Nat.mul_add_distr_r.
  rewrite Nat.add_assoc. change (p x=(used x)*p x). now rewrite h,Nat.mul_1_l.
Qed.

Lemma bill_parts xs : wins xs -> length xs=16 -> forall p,bill p xs =
    qty 1 xs*p 1+qty 16 xs*p 16+qty 49 xs*p 49+qty 64 xs*p 64+qty 32 xs*p 32+qty 33 xs*p 33+qty 48 xs*p 48+qty 17 xs*p 17 + bill p (extras xs).
Proof.
  intros h n p. pose proof (exhaust _ h n) as a. clear h n.
  unfold extras,qty. rewrite <-cost_filter. induction xs as [|x s ih];cbn [bill];[lia|].
  specialize (ih (fun i m=>a i (or_intror m))).
  pose proof (port_cost x p (a x (or_introl eq_refl))). rewrite !Nat.mul_add_distr_r. lia.
Qed.

Lemma corners xs : qty 31 xs+qty 15 xs<=bill L xs /\ qty 50 xs+qty 34 xs<=bill H xs.
Proof.
  unfold qty. induction xs as [|x s ih];cbn [bill];[lia|].
  assert (q:on 31 x+on 15 x<=L x /\ on 50 x+on 34 x<=H x).
  { unfold on. destruct (Nat.eqb_spec 31 x) as [<-|];[vm_compute;lia|].
    destruct (Nat.eqb_spec 15 x) as [<-|];[vm_compute;lia|].
    destruct (Nat.eqb_spec 50 x) as [<-|];[vm_compute;lia|].
    destruct (Nat.eqb_spec 34 x) as [<-|];[vm_compute;lia|lia]. }
  lia.
Qed.

Record Tight (xs:list nat) : Prop := {
  ends : 4<=qty 1 xs+qty 64 xs;
  sumLeft : qty 1 xs+qty 32 xs+bill H xs=4;
  sumRight : qty 64 xs+qty 33 xs+bill L xs=4;
  north : qty 16 xs+qty 48 xs=4;
  south : qty 49 xs+qty 17 xs=4;
  chargedL : bill L xs<=qty 32 xs;
  chargedH : bill H xs<=qty 33 xs;
  smallL : qty 48 xs+qty 17 xs<=bill L xs;
  smallH : qty 48 xs+qty 17 xs<=bill H xs
}.

Lemma tight xs : wins xs -> length xs=16 -> Tight xs.
Proof.
  intros h l. pose proof (budget xs) as p. rewrite accounts in p. unfold headCounts in p.
  pose proof (leftEnd xs h). pose proof (rightEnd xs h).
  pose proof (middleA xs h). pose proof (middleB xs h).
  pose proof (earlier xs h). pose proof (later xs h).
  pose proof (edgeA xs h). pose proof (edgeB xs h).
  pose proof (spareA xs h). pose proof (spareB xs h).
  pose proof (corners xs). pose proof (none_at _ h l).
  pose proof (rails_bound _ h ltac:(lia)).
  constructor;lia.
Qed.

Lemma extras_pair xs i j : length (extras xs)=2 -> i<>j ->
  spare i=true -> spare j=true -> 0<qty i xs -> 0<qty j xs ->
  Permutation (extras xs) [i;j].
Proof.
  intros n d si sj u v.
  assert (a:In i (extras xs)).
  { apply filter_In. split;[apply (proj2 (count_occ_In Nat.eq_dec xs i));now rewrite count|exact si]. }
  assert (b:In j (extras xs)).
  { apply filter_In. split;[apply (proj2 (count_occ_In Nat.eq_dec xs j));now rewrite count|exact sj]. }
  destruct (extras xs) as [|x [|y [|z zs]]];try discriminate.
  cbn [In] in *. destruct a as [a|[a|[]]],b as [b|[b|[]]];subst;try contradiction;
    try congruence;[apply Permutation_refl|apply perm_swap].
Qed.
