From Stdlib Require Import List ZArith Arith Lia Classical_Prop.
Require Import CountGate ClaimOnce LongOrShort ZeroLabels ActualBytes Seats.
Require RowScale.
Import ListNotations.
Open Scope nat_scope.

Definition account (P:nat->Prop) (b:nat) :=
  exists xs:list nat, NoDup xs /\ 1<=length xs<=b /\ forall n, In n xs <-> P n.

Definition seats (P:nat->Prop) (b:nat) :=
  exists (xs:list Z) (f:nat->Z),
    length xs=b /\ (forall n, P n -> In (f n) xs) /\
    (forall x y,P x -> P y -> f x=f y -> x=y).

(* Classical logic is needed only in this passage from finite labels to
   the existence of a complete roster of occupied labels. *)
Lemma roster P b (room:seats P b) (ex:exists a,P a) : account P b.
Proof.
  destruct room as [codes [f [len [fits inj]]]]. destruct ex as [a start].
  assert (enough:forall cs:list Z, exists xs:list nat,
    NoDup xs /\ length xs<=length cs /\ forall n, In n xs <-> P n /\ In (f n) cs).
  { intro cs. induction cs as [|c cs [xs [nd [le all]]]].
    - exists [];split;[apply NoDup_nil|split;[cbn;lia|intro n;simpl;tauto]].
    - destruct (classic (exists n,P n /\ f n=c)) as [[n [hn eq]]|none].
      + destruct (in_dec Nat.eq_dec n xs) as [there|fresh].
        * exists xs. split;[exact nd|split;[cbn;lia|]].
          intro t;cbn. split.
          -- rewrite all;tauto.
          -- intros [ht [same|old]];[|apply all;auto].
             replace t with n by (apply inj;auto;congruence). exact there.
        * exists (n::xs);split;[constructor;assumption|split;[cbn;lia|]].
          intro t. cbn. rewrite all. split.
          -- intros [<-|[ht inc]];auto.
          -- intros [ht [same|old]];[left;apply inj;auto;congruence|auto].
      + exists xs;split;[exact nd|split;[cbn;lia|]].
        intro t;rewrite all. cbn. split;[tauto|].
        intros [ht [same|old]];[exfalso;apply none;exists t;auto|auto]. }
  destruct (enough codes) as [xs [nd [le all]]].
  exists xs;split;[exact nd|split].
  - assert (inc:In a xs) by (apply all;auto).
    destruct xs;[contradiction|cbn in *;lia].
  - intro n;rewrite all. split;[tauto|intro h;auto].
Qed.

Definition bothKinds n := hit n 16 \/ (qualifies n /\ ~hit n 16).
Definition assign16 n : Z := if Nat.eqb n 33 then 16%Z else Z.of_nat (n mod 16).

Lemma occupy (cal:early) (boxes:engine16) : seats bothKinds 17.
Proof.
  exists (map Z.of_nat (seq 0 17)),assign16;split;[reflexivity|].
  assert (eligible:forall n,bothKinds n -> n<>33 -> qualifies n).
  { intros n [yes|[yes _]] ne;[apply strong_paid,additional;auto|exact yes]. }
  split.
  - intros n _. unfold assign16. destruct (Nat.eqb n 33).
    + change (In (Z.of_nat 16) (map Z.of_nat (seq 0 17))). apply in_map,in_seq;lia.
    + apply in_map,in_seq;pose proof (Nat.mod_upper_bound n 16 ltac:(lia));lia.
  - intros x y hx hy eq. unfold assign16 in eq.
    pose proof (Nat.mod_upper_bound x 16 ltac:(lia)).
    pose proof (Nat.mod_upper_bound y 16 ltac:(lia)).
    destruct (Nat.eqb_spec x 33), (Nat.eqb_spec y 33);try lia.
    apply (unique16 cal boxes x y);auto;lia.
Qed.

Lemma shrink (P Q:nat->Prop) b (sub:forall n,P n->Q n) (all:seats Q b) : seats P b.
Proof.
  destruct all as [xs [f [len [fit inj]]]]. exists xs,f. split;[assumption|];split;auto.
Qed.

Definition assign k n : Z :=
  if Nat.eqb n (2*k+1) then (-1)%Z else low (Z.of_nat n).

Lemma slots k w xs (data:Data k w xs) (one:onePer k) : seats (fun n=>hit n k) (S k).
Proof.
  exists ((-1)%Z::map low xs),(assign k). split.
  - cbn [length]. rewrite length_map,(number data);reflexivity.
  - split.
    + intros n h. unfold assign. destruct (Nat.eqb n (2*k+1));[left;reflexivity|].
      right; apply (labels k w xs data); apply hit_label;exact h.
    + intros x y hx hy eq. unfold assign in eq.
      assert (small:forall n, (0<=low (Z.of_nat n))%Z)
        by (intro n;unfold low;apply Z.mod_pos_bound;lia).
      pose proof (small x). pose proof (small y).
      destruct (Nat.eqb_spec x (2*k+1)),(Nat.eqb_spec y (2*k+1));try lia.
      apply one;assumption.
Qed.

Definition local16 := early /\ engine16.
Definition local18 := prefix 18 /\ engine 18 90483 9219679.
Definition local20 := prefix 20 /\ engine 20 111455 12610807.

Theorem limited18 (ok:local18) : onePer 18.
Proof. destruct ok as [front boxes]. eapply one_per;[|exact data18|exact boxes|exact front];left;auto. Qed.
Theorem limited20 (ok:local20) : onePer 20.
Proof. destruct ok as [front boxes]. eapply one_per;[|exact data20|exact boxes|exact front];right;auto. Qed.

Theorem bounds (a:local16) (b:local18) (c:local20) :
   account (fun n=>hit n 16) 17 /\ account (fun n=>hit n 18) 19 /\ account (fun n=>hit n 20) 21.
Proof.
  destruct a as [front boxes]. split;[|split];apply roster.
  - eapply shrink;[|exact (occupy front boxes)]. intros n yes;left;exact yes.
  - exists 33. exact (RowScale.halfway 16).
  - exact (slots _ _ _ data18 (limited18 b)).
  - exists 37. exact (RowScale.halfway 18).
  - exact (slots _ _ _ data20 (limited20 c)).
  - exists 41. exact (RowScale.halfway 20).
Qed.

Theorem remaining (a:local16) : account bothKinds 17.
Proof.
  destruct a as [front boxes]. apply roster;[apply occupy;assumption|].
  exists 33;left;exact (RowScale.halfway 16).
Qed.
