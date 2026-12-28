From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Definition Board := list (option bool).
Fixpoint votes (b:bool)(v:Board) :=
 match v with []=>0 | None::u=>votes b u
 | Some x::u=>if Bool.eqb b x then S (votes b u) else votes b u end.
Fixpoint blanks (v:Board) :=
 match v with []=>0 | None::u=>S (blanks u) | Some _::u=>blanks u end.
Lemma tally v : votes true v + votes false v + blanks v = length v.
Proof. induction v as [|[[|]|] v IH];cbn;lia. Qed.

Definition panel (y z w:nat) : Board :=
 repeat (Some true) y ++ repeat (Some false) z ++ repeat None w.
Lemma tallies y z w :
 votes true (panel y z w)=y /\ votes false (panel y z w)=z /\
 blanks (panel y z w)=w /\ length (panel y z w)=y+z+w.
Proof.
 unfold panel. induction y;[|cbn in *;lia]. cbn.
 induction z;[|cbn in *;lia]. cbn.
 induction w;cbn in *;lia.
Qed.

Inductive Possible (b:bool) : nat->nat->Board->Prop :=
| empty k s : Possible b k s []
| honest k s v : Possible b k s v -> Possible b k s (Some b::v)
| fault k s v x : Possible b k s v -> Possible b (S k) s (x::v)
| delay k s v : Possible b k s v -> Possible b k (S s) (None::v).
Theorem possible_iff b k s v :
 Possible b k s v <-> votes (negb b) v+(blanks v-s)<=k.
Proof.
 split.
 - intro H. induction H; cbn;try lia.
   + destruct b;cbn in *;lia.
   + destruct x as [[|]|],b,s;cbn in *;lia.
 - revert k s. induction v as [|[x|] v IH];intros k s H.
   + constructor.
   + destruct (Bool.bool_dec x b) as [E|E].
     * subst. apply honest. apply IH. destruct b;cbn in *;lia.
     * destruct k.
       -- destruct x,b;cbn in *;try contradiction;lia.
       -- apply fault. apply IH. destruct x,b;cbn in *;try contradiction;lia.
   + destruct s.
     * destruct k;[cbn in H;lia|apply fault;apply IH;cbn in *;lia].
     * apply delay. apply IH. cbn in *;lia.
Qed.
Definition Ambiguous k s v := Possible true k s v /\ Possible false k s v.
Theorem refusal_breaks_tie :
 Possible true 2 0 (panel 2 1 1) /\ ~Possible false 2 0 (panel 2 1 1) /\
 Ambiguous 2 0 (panel 2 2 0).
Proof. unfold Ambiguous. rewrite !possible_iff. cbn. lia. Qed.

(* A history records why every silent seat is silent. *)
Inductive Mark:= cast (x:bool) | refusal | late.
Definition History := list Mark.
Definition erase (h:History) :=
 map (fun m=>match m with cast x=>Some x | _=>None end) h.
Fixpoint refused (h:History):nat :=
 match h with []=>0 | refusal::u=>S (refused u) | _::u=>refused u end.
Fixpoint delayed (h:History):nat :=
 match h with []=>0 | late::u=>S (delayed u) | _::u=>delayed u end.
Definition Valid (b:bool) k s h :=
 votes (negb b) (erase h)+refused h<=k /\ delayed h<=s.
Definition Fits b k s v:=exists h,erase h=v /\ Valid b k s h.
Lemma erased h : blanks (erase h)=refused h+delayed h.
Proof. unfold erase. induction h as [|[x| |] h IH];cbn;lia. Qed.
Lemma fill v r : r<=blanks v -> exists h,erase h=v /\ refused h=r.
Proof.
 revert r. induction v as [|[x|] v IH];intros r H.
 - cbn in H. exists []. split;[reflexivity|cbn;lia].
 - destruct (IH r H) as [h [E R]]. exists (cast x::h). change (Some x::erase h=Some x::v /\ refused h=r). rewrite E;auto.
 - destruct r.
   + destruct (IH 0 ltac:(lia)) as [h [E R]].
     exists (late::h). change (None::erase h=None::v /\ refused h=0). rewrite E;auto.
   + cbn in H. destruct (IH r ltac:(lia)) as [h [E R]].
     exists (refusal::h). change (None::erase h=None::v /\ S (refused h)=S r). rewrite E,R;auto.
Qed.
Theorem fits_iff b k s v : Fits b k s v <-> votes (negb b) v+(blanks v-s)<=k.
Proof.
 split.
 - intros [h [<- [A B]]]. rewrite erased;lia.
 - intro D. destruct (fill v (blanks v-s) ltac:(lia)) as [h [E R]]. exists h.
   split;[auto|]. pose proof (erased h). unfold Valid. rewrite E in *;lia.
Qed.
Definition majority v:=votes false v <? votes true v.
Definition decisive k h :=
 k <? Nat.max (votes true (erase h)) (votes false (erase h))+refused h.
Theorem one_bit_iff k s h : (exists b,Valid b k s h) -> forall b,
 (Valid b k s h <-> decisive k h=false \/ majority (erase h)=b).
Proof.
 intros [q H] b. unfold Valid,decisive,majority in *.
 destruct (Nat.ltb_spec k (Nat.max (votes true (erase h)) (votes false (erase h))+refused h)),
    (Nat.ltb_spec (votes false (erase h)) (votes true (erase h)));
    destruct b,q;cbn [negb] in *;intuition (try discriminate;lia).
Qed.
