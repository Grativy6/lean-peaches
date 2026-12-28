From Stdlib Require Import List Bool Arith PeanoNat ZArith Lia.
Require Import PolynomialRows Pinch Track PascalJet Cell Gate.
Require RowScale.
Import ListNotations.
Open Scope Z_scope.

Inductive Ticket :=
 | Stop (d:nat)
 | Home (e h:nat)
 | Pair (e h s:nat) (a:Z).
Definition check m q B c k (pack:Packet) (ticket:Ticket) :=
  match value pack with
  | a::b::xs=>
    match ticket with
    | Stop d=>stop m k d a b xs
    | Home e h=>home m k e h q B c b xs
    | Pair e h s r=>splitCheck m k e h s q B c (den pack) b xs r
    end
  | _=>false
  end.

Lemma sound m q B c k pack ticket :
   valid m q c k pack -> check m q B c k pack ticket=true -> cleared q B c k.
Proof.
 intros [D [f [g [price [_ [good ref]]]]]]. unfold check.
 destruct (value pack) as [|a [|b xs]];try discriminate.
 assert (link:forall n t,Z.of_nat (S n)=q*(c+t)->g t=D*Sums n k).
 { intros n t h. exact (proj2 (ref _ _ h)). }
 destruct ticket as [d|e h|e h s r].
 - exact (stop_ok _ _ B _ _ _ _ _ _ _ d link good).
 - exact (home_ok _ _ B _ _ _ _ _ _ _ e h link good).
 - exact (split_ok _ _ B _ _ _ _ _ _ _ e h s _ r link good price).
Qed.

Fixpoint warm m q c j := match j with
  | O=>begin
  | S i=>move m q c i (warm m q c i)
  end.

Lemma warm_ok m q c j : valid m q c j (warm m q c j).
Proof. induction j;[apply initial|apply advance;auto]. Qed.

Fixpoint batch m q B c k s xs :=
  match xs with
  | []=>true
  | x::tl=>check m q B c k s x &&
      batch m q B c (S (S k)) (move m q c (S k) (move m q c k s)) tl
  end.

Lemma batch_ok m q B c xs :
  forall k s,valid m q c k s -> batch m q B c k s xs=true ->
  forall i,(i<length xs)%nat -> cleared q B c (k+2*i).
Proof.
 induction xs as [|x xs ih]; intros k s h pass i b; [cbn in b;lia|].
 cbn [batch] in pass. apply andb_true_iff in pass. destruct pass as [p r].
 destruct i as [|i].
 - replace (k+2*0)%nat with k by lia. exact (sound _ _ _ _ _ _ _ h p).
 - replace (k+2*S i)%nat with (S (S k)+2*i)%nat by lia.
   apply (ih _ _ (advance _ _ _ _ _ (advance _ _ _ _ _ h)) r i).
   cbn in b. lia.
Qed.

Definition suite m (q:nat) B c xs :=
   (2*length xs=?q)%nat && batch m (Z.of_nat q) B c (S q) (warm m (Z.of_nat q) c (S q)) xs.
Definition band q B c :=
   forall k,(q<=k<2*q)%nat -> (exists v,k=(2*v+1)%nat) -> cleared (Z.of_nat q) B c k.
Lemma suite_ok m q B c xs : suite m q B c xs=true -> band q B c.
Proof.
 unfold suite. rewrite andb_true_iff,Nat.eqb_eq. intros [len h] k range [v odd].
 pose proof (batch_ok _ _ _ _ _ _ _ (warm_ok _ _ _ _) h (v-length xs)%nat ltac:(lia)) as a.
 replace (S q+2*(v-length xs))%nat with k in a by lia. exact a.
Qed.
