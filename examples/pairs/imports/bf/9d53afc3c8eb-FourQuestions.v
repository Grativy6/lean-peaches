From Stdlib Require Import Arith ZArith List Lia Bool.
Require CloseLimits NineLimits.
Import ListNotations.
Open Scope nat_scope.

Definition hit n k := 2<=k /\ k<=9 /\ NineLimits.widthCost n k.
Definition digit i n := n / 2^i mod 2.
Definition low n := n mod 16.
Definition up n := n/2 mod 16.
Definition key b := if b mod 2 =? 0 then 2 else if b <? 5 then 8+b/2 else b/2.
Definition row v := if v=?13 then 90 else 2*v+1.
Definition limit v := if v=?13 then 2 else if v=?11 then 3 else v.

Theorem recover n k (ok:hit n k) :
  key (low n)=k /\ row (up n)=n /\ limit (up n)=k.
Proof.
  destruct ok as [a [b h]]. apply (CloseLimits.original _ _ a b) in h.
  destruct h as [->|[[-> ->]|[-> ->]]];[|now vm_compute;auto|now vm_compute;auto].
  do 10 (destruct k as [|k];[first [lia|vm_compute;auto]|]). lia.
Qed.

Theorem shorter : hit 7 3 /\ hit 23 3 /\ 7<>23 /\ low 7=low 23.
Proof.
  unfold hit. rewrite !(CloseLimits.original _ 3 ltac:(lia) ltac:(lia)).
  change (low 7=low 23) with (7=7). lia.
Qed.

Definition enough i (f:nat->nat) :=
  (forall n k,hit n k->f n<4) /\
  forall x a y b,hit x a -> hit y b -> digit i x=digit i y -> f x=f y -> a=b.
Definition group i := match i with
  | 1=>[(90,2);(7,3);(11,5);(15,7);(19,9)]
  | 2=>[(90,2);(9,4);(11,5);(17,8);(19,9)]
  | 3=>[(90,2);(9,4);(11,5);(13,6);(15,7)]
  | _=>[(5,2);(7,3);(9,4);(11,5);(13,6)]
  end.
Definition answer i := match i with 0 | 1 | 3 => 1 | _ => 0 end.

Lemma valid i : length (group i)=5 /\ NoDup (map snd (group i)) /\
    forall p, In p (group i) ->
    hit (fst p) (snd p) /\ digit i (fst p)=answer i.
Proof.
  assert (raw:forall n k,2<=k -> k<=9 ->
      n=2*k+1 \/ (k=2 /\ n=90) \/ (k=3 /\ n=23) -> hit n k).
  { intros n k a b e. split;[assumption|]. split;[assumption|].
    apply CloseLimits.original;assumption. }
  assert (tall:forall k n, n<16 -> digit (S (S (S (S k)))) n=0).
  { intros k n lt. unfold digit. rewrite Nat.div_small;[reflexivity|].
    eapply Nat.lt_le_trans;[exact lt|]. change 16 with (2^4).
    apply Nat.pow_le_mono_r;lia. }
  destruct i as [|[|[|[|i]]]]; split;try reflexivity.
  all: split;[cbn [group map snd];repeat constructor;cbn;intuition lia|].
  all: intros p [<-|[<-|[<-|[<-|[<-|[]]]]]];cbn [fst snd];split;
      first [apply raw;lia|reflexivity|apply tall;lia].
Qed.

Lemma distinct (xs:list (nat*nat)) (f:nat->nat)
    (ok:NoDup (map snd xs))
    (separate:forall a b,In a xs->In b xs->f (fst a)=f (fst b)->snd a=snd b) :
   NoDup (map (fun a=>f (fst a)) xs).
Proof.
  induction xs as [|a xs ih];[constructor|].
  cbn [map] in *. inversion ok as [|c l new rest];subst. constructor.
  - intro m. apply in_map_iff in m. destruct m as [b [eq p]]. apply new.
    rewrite (separate a b (in_eq _ _) (in_cons _ _ _ p) (eq_sym eq)).
    now apply in_map.
  - apply ih;[assumption|]. intros b c u v;apply separate;now right.
Qed.

Theorem lower i f : ~enough i f.
Proof.
  intros [size read]. destruct (valid i) as [l [nd xs]].
  assert (fresh:NoDup (map (fun p=>f (fst p)) (group i))).
  { apply distinct;[exact nd|]. intros a b m p same.
    destruct (xs _ m) as [ax c]. destruct (xs _ p) as [by0 d].
    apply read with (x:=fst a) (y:=fst b);congruence. }
  assert (sub:incl (map (fun p=>f (fst p)) (group i)) (seq 0 4)).
  { intros v h. apply in_map_iff in h. destruct h as [p [<- m]].
    apply in_seq. pose proof (size _ _ (proj1 (xs p m)));lia. }
  pose proof (NoDup_incl_length fresh sub).
  rewrite length_map,l,length_seq in H;lia.
Qed.
