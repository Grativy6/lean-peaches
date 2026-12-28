(* Room A. Compare two counts on the cube by splitting symmetric chains.
   No cardinal estimate or chain decomposition is assumed. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import VoteOverlap.
Import ListNotations.

Definition on (x:mask) i := nth i x false=true.
Definition below (x y:mask) := forall i,on x i -> on y i.
Lemma prefix (x y:mask) a b :
  (a=true -> b=true) -> below x y -> below (a::x) (b::y).
Proof. intros e p [|i]; [exact e|exact (p i)]. Qed.

Fixpoint run n (f:nat->nat) :=
  match n with 0=>0 | S k=>f 0 + run k (fun i=>f (S i)) end.
Lemma run_plus n (f g:nat->nat) :
  run n (fun i=>f i+g i) = run n f + run n g.
Proof.
  revert f g. induction n as [|n ih];intros;[reflexivity|].
  cbn. rewrite ih. lia.
Qed.
Lemma increase n f g :
  (forall i,i<n -> f i <= g i) -> run n f <= run n g.
Proof.
  revert f g. induction n;intros;[reflexivity|].
  cbn. apply Nat.add_le_mono;[apply H;lia|].
  apply IHn. intros. apply H;lia.
Qed.
Lemma unitSum n (f:nat->nat) :
  (forall i,i<n -> f i<=1) -> run n f <= n.
Proof.
  revert f. induction n;intros;[reflexivity|].
  cbn. specialize (IHn (fun i=>f (S i)) ltac:(intros;apply H;lia)).
  specialize (H 0 ltac:(lia)). lia.
Qed.
Lemma segment n b w f : b+w<=n ->
  (forall i,b<=i<b+w -> 1<=f i) -> w<=run n f.
Proof.
  revert b w f. induction n;intros;[lia|]. cbn.
  destruct b,w;try lia.
  - specialize (IHn 0 w (fun i=>f (S i)) ltac:(lia) ltac:(intros;apply H0;lia)).
    specialize (H0 0 ltac:(lia));lia.
  - specialize (IHn b (S w) (fun i=>f (S i)) ltac:(lia) ltac:(intros;apply H0;lia)). lia.
Qed.

Fixpoint mass n (f:mask->nat) :=
  match n with 0=>f [] | S k=>mass k (fun x=>f (false::x)+f (true::x)) end.
Definition chain d b n (c:nat->mask) :=
  2*b+n=d+1 /\
  (forall i,i<n -> length (c i)=d /\ wt (c i)=b+i) /\
  forall i j,i<=j -> j<n -> below (c i) (c j).
Definition long (c:nat->mask) i :=
  match i with 0=>false::c 0 | S j=>true::c j end.
Definition short (c:nat->mask) i := false::c (S i).
Lemma longer d b n c : chain d b (S n) c -> chain (S d) b (S (S n)) (long c).
Proof.
  intros [E [W B]]. split;[lia|]. split.
  - intros [|i] L; [specialize (W 0 ltac:(lia))|specialize (W i ltac:(lia))]; cbn;lia.
  - intros [|i] [|j] I J; try lia;apply prefix;[easy| |easy| |easy| ];apply B;lia.
Qed.
Lemma shorter d b n c : chain d b (S n) c -> chain (S d) (S b) n (short c).
Proof.
  intros [E [W B]]. split;[lia|]. split.
  - intros i L; specialize (W (S i) ltac:(lia));unfold short;cbn;lia.
  - intros i j I J;apply prefix;[easy|apply B;lia].
Qed.

Theorem compare_cube d f g :
 (forall b n c,chain d b n c ->
   run n (fun i=>f (c i))<=run n (fun i=>g (c i))) -> mass d f <= mass d g.
Proof.
  revert f g. induction d as [|d ih];intros f g H.
  - specialize (H 0 1 (fun _=>[]) ltac:(unfold chain;cbn;repeat split;try lia;unfold below;auto)).
    cbn in *;lia.
  - cbn [mass]. apply ih. intros b [|n] c C;[easy|].
    pose proof (H _ _ _ (longer _ _ _ _ C)) as A.
    pose proof (H _ _ _ (shorter _ _ _ _ C)) as B.
    cbn [run long] in A |- *. unfold short in B. rewrite !run_plus. lia.
Qed.

Definition eqM := list_eq_dec Bool.bool_dec.
Definition indicator (xs:list mask) (x:mask) := if in_dec eqM x xs then 1 else 0.
Lemma member1 xs x : In x xs -> indicator xs x=1.
Proof. unfold indicator;destruct in_dec;tauto. Qed.
Lemma member0 xs x : ~In x xs -> indicator xs x=0.
Proof. unfold indicator;destruct in_dec;tauto. Qed.
Lemma size1 xs x : indicator xs x<=1.
Proof. unfold indicator;destruct in_dec;lia. Qed.
Lemma mass_ext d f g : (forall x,length x=d -> f x=g x) -> mass d f = mass d g.
Proof.
  revert f g. induction d;intros;[apply H;easy|].
  cbn [mass]. apply IHd. intros x L. rewrite !H by (cbn;lia). reflexivity.
Qed.
Lemma plus_mass d f g : mass d (fun x=>f x+g x) = mass d f + mass d g.
Proof.
  revert f g. induction d;intros;[easy|]. cbn [mass]. rewrite <-IHd.
  apply mass_ext;intros;lia.
Qed.
Lemma mass0 d : mass d (fun _=>0)=0.
Proof. induction d;cbn;auto. Qed.
Lemma singleton x : mass (length x) (indicator [x])=1.
Proof.
  induction x as [|b x ih];[easy|]. cbn [length mass]. rewrite <-ih.
  apply mass_ext. intros y _. destruct (eqM x y) as [->|ne].
  - destruct b;unfold indicator;repeat destruct in_dec;cbn in *;intuition congruence.
  - unfold indicator;repeat destruct in_dec;cbn in *;intuition congruence.
Qed.
Lemma number d xs : NoDup xs -> (forall x,In x xs -> length x=d) ->
  mass d (indicator xs)=length xs.
Proof.
  intro N. induction N as [|x xs ne N ih];intro L.
  - transitivity (mass d (fun _=>0));[apply mass_ext;intros;apply member0;auto|apply mass0].
  - specialize (ih ltac:(intros;apply L;cbn;auto)).
    pose proof (singleton x) as S. rewrite (L x ltac:(cbn;auto)) in S.
    transitivity (mass d (fun y=>indicator [x] y+indicator xs y)).
    + apply mass_ext. intros y _. destruct (eqM x y) as [->|e].
      * rewrite (member0 xs y) by assumption. rewrite !member1 by (cbn;auto);easy.
      * rewrite (member0 [x] y) by (cbn;tauto).
        unfold indicator. destruct in_dec,in_dec;cbn in *;tauto.
    + rewrite plus_mass,S,ih;easy.
Qed.

Definition takeIf (f:nat->nat) i := f i =? 1.
Lemma visits n f :
  (forall i,i<n -> f i<=1) ->
  run n f=length (filter (takeIf f) (seq 0 n)).
Proof.
  assert (A : forall l b g, (forall i,i<l -> g (b+i)<=1) ->
           run l (fun i=>g (b+i))=length (filter (takeIf g) (seq b l))).
  { induction l;intros b g h;[easy|]. cbn [run seq filter].
    specialize (IHl (S b) g ltac:(intros i I;replace (S b+i) with (b+S i) by lia;
                                  apply h;lia)).
    assert (E : run l (fun i=>g (b+S i))=run l (fun i=>g (S b+i))).
    { apply Nat.le_antisymm;apply increase;intros;rewrite Nat.add_succ_r;easy. }
    rewrite E, IHl, Nat.add_0_r.
    specialize (h 0 ltac:(lia)). rewrite Nat.add_0_r in h. unfold takeIf.
    destruct (Nat.eqb_spec (g b) 1);cbn [length];lia. }
  exact (A n 0 f).
Qed.
Lemma separate n f q (paint:nat->nat) :
  (forall i,i<n -> f i<=1) ->
  (forall i,i<n -> f i=1 -> paint i<q) ->
  (forall i j,i<j -> j<n -> f i=1 -> f j=1 -> paint i<>paint j) ->
  run n f<=q.
Proof.
  intros L B D. rewrite visits by assumption. set (s:=filter (takeIf f) (seq 0 n)).
  assert (P : forall i,In i s -> i<n /\ f i=1).
  { unfold s,takeIf. intros i I. rewrite filter_In,in_seq,Nat.eqb_eq in I;lia. }
  rewrite <-(length_map paint s),<-(length_seq q 0).
  apply NoDup_incl_length.
  - apply coded;[apply NoDup_filter,seq_NoDup|].
    intros a b A E eq. apply P in A. apply P in E.
    destruct (Nat.lt_trichotomy a b) as [l|[l|l]];[exfalso;apply (D a b)|easy|exfalso;apply (D b a)];try lia;congruence.
  - intros x H. apply in_map_iff in H as [i [<- I]]. apply P in I. apply in_seq.
    specialize (B i ltac:(lia) ltac:(lia));lia.
Qed.
