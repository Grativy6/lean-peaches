From Stdlib Require Import Arith Bool Lia.
Require Import BlindReview.

Definition Code := nat->nat.
Definition Board := nat->option bool.
Definition dist n i j := if i <=? j then j-i else n+j-i.
Definition free n k i x := dist n i x<k.
Definition reliable n k t i x := k<=dist n i x<=k+t.

(* Only the n entries inside the ring are observed. There are t+1 reliable
   seats. Allowing t of them to be absent means at least one must speak. *)
Definition valid (n k t i:nat)(b:bool)(v:Board) x :=
 match v x with
 | None=>True
 | Some d=>free n k i x \/ (reliable n k t i x /\ d=b)
 end.
Definition Admits n k t i b (v:Board) :=
 (forall x,x<n -> valid n k t i b v x) /\
 exists x, x<n /\ reliable n k t i x /\ v x=Some b.
Definition clash n k t i j :=
 exists v, Admits n k t i true v /\ Admits n k t j false v.
Definition vote n k t (c:Code) :=
 exists f:nat->Board->bool, forall i,i<n -> forall b v,
   Admits n k t i b v -> f (c i) v=b.
Definition solvable n k t :=
 exists f:Board->bool, forall i,i<n -> forall b v,
   Admits n k t i b v -> f v=b.
Definition tight n h (c:Code) :=
 forall i j,i<j -> j<n -> c i=c j -> j-i<h \/ n+i-j<h.
Definition apart:=Spaced.
Definition seating n r c := exists b check, Exact n r c b check.
Definition separates n (a b:Code) :=
 forall i j, i<n -> j<n -> a i=a j -> b i=b j -> i=j.

Lemma small n i j : i<n -> j<n -> dist n i j<n.
Proof. intros. unfold dist;destruct (Nat.leb_spec i j);lia. Qed.

Lemma clockwise n k t i j : k+t<n -> 0<k -> i<n -> j<n ->
 ((exists x,x<n /\ reliable n k t i x /\ free n k j x) <->
   0<dist n i j<=k+t).
Proof.
 intros R K I J. unfold reliable,free,dist. split.
 - intros [x [X [A B]]]. destruct (Nat.leb_spec i x),(Nat.leb_spec j x),(Nat.leb_spec i j);lia.
 - intro H. destruct (le_lt_dec k (if i <=? j then j-i else n+j-i)).
   + exists j. rewrite Nat.leb_refl. lia.
   + exists (if i+k <? n then i+k else i+k-n).
     destruct (Nat.ltb_spec (i+k) n);
       destruct (Nat.leb_spec i j);repeat match goal with
       | |- context [if ?a <=? ?b then _ else _]=>destruct (Nat.leb_spec a b)
       end;lia.
Qed.

Lemma imitate n k t i j b v : Admits n k t i b v -> Admits n k t j (negb b) v ->
 exists x,x<n /\ reliable n k t i x /\ free n k j x.
Proof.
 intros [_ [x [X [T P]]]] [E _]. exists x. split;[exact X|]. split;[exact T|].
 specialize (E x X). unfold valid in E. rewrite P in E. destruct E as [F|[_ A]];[auto|destruct b;discriminate].
Qed.

Theorem crossed n k t i j : k+t<n -> 0<k -> i<n -> j<n ->
 (clash n k t i j <->
  0<dist n i j /\ dist n i j<=k+t /\ 0<dist n j i /\ dist n j i<=k+t).
Proof.
 intros R K I J. pose proof (clockwise _ _ _ _ _ R K I J) as L.
 pose proof (clockwise _ _ _ _ _ R K J I) as M. split.
 - intros [v [A B]].
   pose proof (proj1 L (imitate _ _ _ _ _ true _ A B)).
   pose proof (proj1 M (imitate _ _ _ _ _ false _ B A)). tauto.
 - intros [a [b [c d]]].
   destruct (proj2 L (conj a b)) as [x [X [U F]]].
   destruct (proj2 M (conj c d)) as [y [Y [V G]]].
   assert (x<>y) by (intro E;subst y;unfold reliable,free in *;lia).
   exists (fun z=>if z=?x then Some true else if z=?y then Some false else None).
   split;split.
   + intros z Z. unfold valid. destruct (Nat.eqb_spec z x);subst;[tauto|].
     destruct (Nat.eqb_spec z y);subst;tauto.
   + exists x. rewrite Nat.eqb_refl. auto.
   + intros z Z. unfold valid. destruct (Nat.eqb_spec z x);subst;[tauto|].
     destruct (Nat.eqb_spec z y);subst;tauto.
   + exists y. rewrite Nat.eqb_refl. destruct (Nat.eqb_spec y x);[congruence|auto].
Qed.

(* Finite searches used for the vote officer. *)
Lemma any_dec (P:nat->Prop) (dec:forall i,{P i}+{~P i}) n :
 {exists i,i<n /\ P i}+{~exists i,i<n /\ P i}.
Proof.
 induction n as [|n IH].
 - right. intros [i [X _]]. lia.
 - destruct (dec n) as [T|F].
   + left. exists n. auto.
   + destruct IH as [found|H].
     * left. destruct found as [i [I E]]. exists i. auto.
     * right. intros [i [I E]]. destruct (Nat.eq_dec i n);[subst;contradiction|apply H;exists i;split;auto;lia].
Defined.
Lemma every_dec (P:nat->Prop) (dec:forall i,{P i}+{~P i}) n :
 {forall i,i<n -> P i}+{~forall i,i<n -> P i}.
Proof.
 induction n as [|n IH].
 - left;intros;lia.
 - destruct IH as [H|H].
   + destruct (dec n) as [T|F].
     * left. intros i I. destruct (Nat.eq_dec i n);[subst;auto|apply H;lia].
     * right. intro E. apply F. apply E;lia.
   + right. intro E. apply H. intros i I. apply E;lia.
Defined.
Lemma and_dec (A B:Prop) : {A}+{~A}->{B}+{~B}->{A /\ B}+{~(A /\ B)}.
Proof. intros [|][|]; [left|right|right|right];tauto. Defined.
Lemma or_dec (A B:Prop) : {A}+{~A}->{B}+{~B}->{A \/ B}+{~(A \/ B)}.
Proof. intros [|][|]; [left|left|left|right];tauto. Defined.
Lemma admitted_dec n k t i b v : {Admits n k t i b v}+{~Admits n k t i b v}.
Proof.
 unfold Admits. apply and_dec.
 - apply every_dec. intro x. unfold valid,free,reliable. destruct (v x) as [d|];[|left;trivial].
   apply or_dec; [apply lt_dec|]. apply and_dec; [apply and_dec;apply le_dec|apply Bool.bool_dec].
 - apply any_dec. intro x. unfold reliable. apply and_dec;[apply and_dec;apply le_dec|].
   destruct (v x) as [d|];[destruct (Bool.bool_dec d b);[left|right];congruence|right;discriminate].
Defined.
Definition canSayYes n k t (a:Code) (u:nat) v :=
 exists i,i<n /\ (a i=u /\ Admits n k t i true v).
Definition decide_yes n k t a u v : {canSayYes n k t a u v}+{~canSayYes n k t a u v}.
Proof. apply any_dec;intro i;apply and_dec;[apply Nat.eq_dec|apply admitted_dec]. Defined.

Theorem vote_iff n k t a : k+t<n -> 0<k ->
 (vote n k t a <-> tight n (n-(k+t)) a).
Proof.
 intros R K. split.
 - intros [f G] i j I J E.
   assert (bad:~clash n k t i j).
   { intros [v [P Q]]. specialize (G i ltac:(lia) true v P) as L.
     rewrite E,(G j J false v Q) in L. discriminate. }
   rewrite (crossed n k t i j ltac:(lia) K ltac:(lia) J) in bad.
   unfold dist in bad. destruct (Nat.leb_spec i j),(Nat.leb_spec j i);lia.
 - intro D. exists (fun u v=>if decide_yes n k t a u v then true else false).
   intros j J b v H. destruct (decide_yes n k t a (a j) v) as [Y|N]; destruct b;try reflexivity.
   + destruct Y as [i [I [E T]]].
     pose proof (proj1 (crossed n k t i j R K I J) (ex_intro _ v (conj T H))) as L.
     unfold dist in L. destruct (Nat.lt_trichotomy i j) as [A|[A|A]].
     * specialize (D i j A J E). destruct (Nat.leb_spec i j),(Nat.leb_spec j i);lia.
     * subst j. rewrite Nat.leb_refl in L. lia.
     * specialize (D j i A I (eq_sym E)). destruct (Nat.leb_spec i j),(Nat.leb_spec j i);lia.
   + exfalso. apply N. exists j;auto.
Qed.

Theorem circle_iff n k t : k+t<n -> 0<k -> (solvable n k t <-> 2*(k+t)<n).
Proof.
 intros R K.
 assert (F:solvable n k t <-> vote n k t (fun _=>0)).
 { split.
   - intros [f W]. exists (fun _=>f);assumption.
   - intros [f W]. exists (f 0);assumption. }
 rewrite F,(vote_iff _ _ _ _ R K). unfold tight. split.
 - intro H. specialize (H 0 (k+t) ltac:(lia) R eq_refl). lia.
 - intros gap i j I J E. lia.
Qed.
Theorem five_names_iff n : 3<=n -> (solvable n 1 1 <-> 5<=n).
Proof. intro H. rewrite (circle_iff n 1 1) by lia. lia. Qed.

Theorem seating_iff n r c : r<=n -> (seating n r c <-> apart n (n+1-r) c).
Proof.
 intro H. split.
 - intros [b [check ok]]. exact (proj1 (notes_spaced _ _ _ _ _ H ok)).
 - intro P. exists c,Nat.eqb. apply compare_spaced;auto.
Qed.
Theorem joint n k t a b : k+t<n -> 0<k -> vote n k t a ->
 seating n (k+t+1) b -> separates n a b.
Proof.
 intros R K V S. apply (vote_iff _ _ _ _ R K) in V.
 apply (seating_iff n (k+t+1) b ltac:(lia)) in S.
 intros i j I J E F. destruct (Nat.lt_trichotomy i j) as [L|[L|L]].
 - specialize (V i j L J E). specialize (S i j L J F). lia.
 - assumption.
 - specialize (V j i L I (eq_sym E)). specialize (S j i L I (eq_sym F)). lia.
Qed.
Theorem shared n k t a : k+t<n -> 0<k ->
 ((vote n k t a /\ seating n (k+t+1) a) <-> separates n a a).
Proof.
 intros R K. split;[intros [V S];eapply joint;eauto|].
 intro H. rewrite (vote_iff _ _ _ _ R K),(seating_iff n (k+t+1) a) by lia.
 split; intros i j L J E; specialize (H i j ltac:(lia) J E E);lia.
Qed.
