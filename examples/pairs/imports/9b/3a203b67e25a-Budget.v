(* Split the slots into nearly equal clusters. Each old name keeps a
   contiguous interval of length 16. The new name covers the middle. *)
From Stdlib Require Import Arith PeanoNat Lia List Bool.
Require Import PrefixRead ChangedNames SharedEnds Reach.
Import ListNotations.

Definition first e j := 17/e*j + Nat.min (17 mod e) j.
Definition group e i :=
  let b:=17/e in let a:=17 mod e in
  if i<?(b+1)*a then i/(b+1) else a+(i-(b+1)*a)/b.
Definition middle e j := (first e j+first e (j+1)+1)/2.
Definition low e j := 17*first e j+16*(middle e j-first e j).
Definition high e j := low e j+(first e (j+1)-first e j).
Definition assign e x :=
  let j:=group e (x/17) in
  if x<?low e j then first e j+(x-17*first e j)/16
  else if x<?high e j then 17+j else middle e j+(x-high e j)/16.
Definition origin e y :=
  if y<?17 then
    let j:=group e y in
    if y<?middle e j then 17*first e j+16*(y-first e j)
    else high e j+16*(y-middle e j)
  else low e (y-17).

Definition check e :=
  forallb (fun x=>
    let y:=assign e x in let a:=origin e y in
    ((y<?17+e) && (a<=?x) && (x<?a+16))%bool) (seq 0 289) &&
  (cost 17 17 (assign e)=?target (17+e)).
Lemma checked : forallb check (seq 2 8)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem design e : 2<=e<=9 ->
  works 289 17 (17+e) 16 (assign e) (tail 16) /\
  cost 17 17 (assign e)=target (17+e).
Proof.
  intro E. pose proof checked as H. rewrite forallb_forall in H.
  specialize (H e ltac:(apply in_seq;lia)). unfold check in H.
  rewrite andb_true_iff,forallb_forall,Nat.eqb_eq in H. destruct H as [W T].
  assert (V : forall x,x<289 -> assign e x<17+e /\
            origin e (assign e x)<=x /\ x<origin e (assign e x)+16).
  { intros x X. specialize (W x ltac:(apply in_seq;lia)).
    rewrite !andb_true_iff,Nat.ltb_lt,Nat.leb_le,Nat.ltb_lt in W;lia. }
  split;[|easy]. split;[intros i I;apply (V i I)|].
  split;[intros i _;apply Nat.mod_upper_bound;lia|].
  apply add_tail;try lia. intros x y X Y L K.
  specialize (V x X) as U. specialize (V y Y). rewrite K in U;lia.
Qed.

Definition budget s m := exists f g,works 289 17 s 16 f g /\ cost 17 17 f<=m.
Theorem optimum s m : budget s m <-> 19<=s /\ target s<=m.
Proof.
  split.
  - intros [f [g [H C]]].
    pose proof (proj1 (together 289 17 s 16 ltac:(lia)) (ex_intro _ f (ex_intro _ g H))).
    pose proof (minimum _ _ _ H);lia.
  - intros [A B]. set (e:=Nat.min (s-17) 9).
    destruct (design e ltac:(unfold e;lia)) as [[F G] C].
    exists (assign e),(tail 16). split.
    + split;[intros i I;specialize (F i I);unfold e in *;lia|easy].
    + rewrite C. unfold target,e in *;lia.
Qed.
