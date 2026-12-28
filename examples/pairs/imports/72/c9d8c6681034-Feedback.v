(* A decision uses the previous answer word as a binary index into
   the next row of the agenda. A single index is a constant instruction. *)
From Stdlib Require Import List Bool Arith PeanoNat ZArith Lia.
Require Import PolynomialRows FitWord Cells20 RowCharge Witness20 Panels20 Twenty.
Require VoteOverlap.
Import ListNotations.
Open Scope nat_scope.

Definition Agenda := list Panel.
Definition q5 : Agenda := [[5];[3;1];[0;6;3;0];[2;1;0;4;0;4;6;2];[1;4;0;0;2;2;0;1;0;0;0;6;0;0;0;6]].
Definition wait : Agenda := [[1];[3];[4];[5];[2;2;2;6;2;2;2;6;2;6;2;6;2;6;2;6]].
Definition q6 : Agenda := [[0];[1];[2];[4;4;4;4;3;3;3;3];[5];[6]].
Definition index (a:Panel) k := nth k a (hd 0 a).
Fixpoint run (t:Agenda) (k:nat) (x:Z) : list bool :=
  match t with
  | []=>[]
  | a::u=> let b:=digit x (index a k) in b::run u (2*k+(if b then 1 else 0)) x
  end.
Definition steps T n := run T 0 (word n).
Definition directs d N (send:Z->list bool) := forall x y,
  (N<=x)%Z -> (N<=y)%Z -> pass d x -> pass d y ->
  send x=send y -> close (target d) x y.
Definition restricted t := forallb (fun a=>forallb (fun i=>i<?7) a) t.
Definition verify t u := restricted t &&
  unique (map (fun n=>(steps t n,(n mod bits 8)%Z)) (rows u)).
Lemma short t k x : length (run t k x)=length t.
Proof. revert k. induction t;intro k;[easy|]. cbn [run length]. now rewrite IHt. Qed.
Lemma small a k : forallb (fun i=>i<?7) a=true -> index a k<7.
Proof.
  intro H. rewrite forallb_forall in H. unfold index.
  destruct (lt_dec k (length a)).
  - apply Nat.ltb_lt,H,nth_In;easy.
  - rewrite nth_overflow by lia. destruct a;[cbn;lia|apply Nat.ltb_lt,H;left;easy].
Qed.
Lemma follows t k x y : restricted t=true -> obs 7 x=obs 7 y ->
  run t k (word x)=run t k (word y).
Proof.
  revert k. induction t as [|a t ih];intros k R E;[easy|].
  unfold restricted in R. cbn [forallb] in R. rewrite andb_true_iff in R.
  cbn [run]. rewrite (bit_same _ _ _ _ E (small _ k (proj1 R))).
  rewrite (ih _ (proj2 R) E);easy.
Qed.
Lemma checked : verify q5 0=true /\ verify wait 1=true /\ verify q6 0=true.
Proof. vm_compute;auto. Qed.
