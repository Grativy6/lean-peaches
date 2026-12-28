(* Finite rosters. Lengths are binary integers while the witnesses are
   ordinary lists, needed only existentially. No huge list is evaluated. *)
From Stdlib Require Import List ZArith Arith Lia.
Import ListNotations.
Open Scope Z_scope.

Definition counts (P:Z->Prop) n :=
  exists xs:list Z, NoDup xs /\ Z.of_nat (length xs)=n /\
       forall z, P z <-> In z xs.

Lemma recount P Q n m : counts P n ->
   (forall z,P z <-> Q z) -> n=m -> counts Q m.
Proof.
  intros [xs [U [N R]]] E <-. exists xs;repeat split;try assumption;
     intro H;apply (R _) || apply (E _);firstorder.
Qed.

Lemma both_lists P Q n m : counts P n -> counts Q m ->
    (forall z,P z -> Q z -> False) -> counts (fun z=>P z \/ Q z) (n+m).
Proof.
  intros [xs [U [N R]]] [ys [V [M S]]] D.
  exists (xs++ys);split.
  - apply NoDup_app;[assumption|assumption|].
    intros a A B;apply (D a);[apply R|apply S];assumption.
  - split;[rewrite length_app,Nat2Z.inj_add,N,M;reflexivity|].
    intro z;rewrite in_app_iff,R,S;tauto.
Qed.

Lemma maybe (b:bool) t : counts (fun z=>b=true /\ z=t) (if b then 1 else 0).
Proof.
  destruct b.
  - exists [t];split;[constructor;[easy|constructor]|]. split;[easy|].
    intro z;cbn;intuition congruence.
  - exists []; split;[constructor|]. split;[easy|].
    intro z;cbn;intuition congruence.
Qed.

Lemma relabel (P Q:Z->Prop) n (g:Z->Z) : counts P n ->
   (forall z,Q z -> P (g z)) ->
   (forall y,P y -> exists z,Q z /\ g z=y /\ forall w,Q w -> g w=y -> w=z) ->
   counts Q n.
Proof.
  intros [xs [U [N R]]] range each.
  assert (pre:forall l:list Z,(forall x,In x l->P x) ->
       exists r,map g r=l /\ forall x,In x r->Q x).
  { induction l as [|x l I];intro T.
    - exists [];split;easy.
    - destruct (each x (T x (or_introl eq_refl))) as [z [Z0 [G _]]].
      destruct (I ltac:(intros;apply T;now right)) as [r [A B]].
      exists (z::r);split;[cbn;now rewrite G,A|].
      intros y [<-|Y];auto. }
  destruct (pre xs (fun x=>proj2 (R x))) as [ys [A B]].
  exists ys. split.
  - apply (NoDup_map_inv g);now rewrite A.
  - split;[now rewrite <- (length_map g),A|].
    intro z;split;[|apply B].
    intro V. pose proof (range _ V) as E.
    destruct (each _ E) as [u [_ [_ uniq]]].
    apply R in E. rewrite <-A,in_map_iff in E;destruct E as [t [T I]].
    replace z with t;[assumption|]. rewrite (uniq t (B _ I) T);symmetry;apply uniq;easy.
Qed.

Lemma injective_list {X Y:Type} (f:X->Y) (xs:list X) :
   (forall x y,f x=f y->x=y) -> NoDup xs -> NoDup (map f xs).
Proof.
  intros I U;induction U;cbn;constructor;[|assumption].
  rewrite in_map_iff;intros [z [E R]];now apply I in E;subst.
Qed.

Lemma span b e : b<=e+1 -> counts (fun i=>b<=i<=e) (e+1-b).
Proof.
  intro E;set (l:=Z.to_nat (e+1-b)).
  exists (map (fun n=>b+Z.of_nat n) (seq 0 l));split.
  - apply injective_list;[intros;lia|apply seq_NoDup].
  - split;[rewrite length_map,length_seq;lia|].
    intro i;rewrite in_map_iff. split.
    + intro H. exists (Z.to_nat (i-b));rewrite in_seq;lia.
    + intros [n [<- I]];apply in_seq in I;lia.
Qed.
