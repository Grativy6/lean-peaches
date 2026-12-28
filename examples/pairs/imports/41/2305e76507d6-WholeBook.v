(* Combine the original Room B book and the newly checked entries. *)
From Stdlib Require Import List ZArith Arith Lia.
Require Import PolynomialRows StripeCell CleanList SortEnds AnyStart
   MeterTable StripeProof Lot0 Lot1 Lot2 Lot3 Register.
Import ListNotations.

Definition book := stripeOdd ++ smallEven ++ smallOdd ++ stripeEven ++ lot0 ++ lot1 ++ lot2 ++ lot3.
Lemma join (u v:list Fact) : forallb check u=true -> forallb check v=true ->
   forallb check (u++v)=true.
Proof. intros A B. rewrite forallb_app,A,B;easy. Qed.
Lemma book_ok : forallb check book=true.
Proof.
  unfold book. apply join;[apply stripeOdd_ok|]. apply join;[apply smallEven_ok|].
  apply join;[apply smallOdd_ok|]. apply join;[apply stripeEven_ok|].
  apply join;[apply lot0_ok|]. apply join;[apply lot1_ok|].
  apply join;[apply lot2_ok|apply lot3_ok].
Qed.
Definition first := checkAt (cell 14 7) 10 6 8 10 10 12.
Lemma first_ok : check first=true.
Proof. vm_compute;reflexivity. Qed.
Definition shelves (us:list Fact) (xs:list nat) := map (fun i=>nth i us first) xs.
Lemma shelved us xs : forallb check us=true -> forallb check (shelves us xs)=true.
Proof.
  intro A. rewrite forallb_forall in A |- *. intros u U.
  apply in_map_iff in U as [i [<- _]].
  destruct (lt_dec i (length us));[apply A,nth_In;assumption|].
  rewrite nth_overflow by lia. exact first_ok.
Qed.
Definition selected := shelves book indices.
Theorem certified : forallb check selected=true.
Proof. exact (shelved _ _ book_ok). Qed.

Definition M := 598566371486443418719064%Z.

Theorem ordered : in_order 83 0 selected=true.
Proof. vm_compute;reflexivity. Qed.
Theorem amount : money 83 selected=M.
Proof. vm_compute;reflexivity. Qed.
Theorem total : length selected=1108%nat.
Proof. unfold selected,shelves. rewrite length_map. vm_compute;reflexivity. Qed.
