(* The original cleared inequalities. Store the large constants as
   binary integers, converting the starting point exactly. *)
From Stdlib Require Import Arith PeanoNat Bool Lia List ZArith.
Require Import PrefixRead Budget.
Definition lo := Z.to_nat 84822.
Definition hi := Z.to_nat 85110.
Local Open Scope Z_scope.
Definition accepts x :=
  0<17 /\ 17<=42 /\ Z.gcd 17 7=1 /\
  42*(17*2972620476)<=42*(7*(1*(Z.of_nat x)^2))+1*(Z.of_nat x)^2 /\
  42*(7*(1*(Z.of_nat x)^2))<=42*(17*2972620476)+1*(Z.of_nat x)^2.
Lemma bounds : Z.of_nat lo=84822 /\ Z.of_nat hi=85110.
Proof. unfold lo,hi;rewrite !Z2Nat.id;lia. Qed.
Local Opaque lo hi.
Lemma where_start x : accepts x <-> (lo<=x /\ x<=hi)%nat.
Proof.
  destruct bounds as [L H]. unfold accepts. assert (G:Z.gcd 17 7=1) by easy.
  split.
  - intros [_ [_ [_ [A B]]]]. split;apply Nat2Z.inj_le;rewrite ?L,?H;nia.
  - intros [A B]. apply Nat2Z.inj_le in A,B. rewrite L in A. rewrite H in B.
    refine (conj _ (conj _ (conj G (conj _ _))));nia.
Qed.
Local Close Scope Z_scope.
Lemma range : hi=lo+288.
Proof. destruct bounds;lia. Qed.
Definition shift x := lo+x.
Definition offset x := x-lo.
Definition phase i j := shift (i+17*j).

Lemma here x : accepts (shift x) <-> x<289.
Proof. unfold shift. rewrite where_start,range;lia. Qed.
Lemma invert x : offset (shift x)=x.
Proof. unfold shift,offset;lia. Qed.
Lemma inside x : accepts x -> offset x<289 /\ shift (offset x)=x.
Proof. unfold offset,shift. rewrite where_start,range;lia. Qed.
Lemma coordinate i j : i<17 -> j<17 ->
  accepts (phase i j) /\ offset (phase i j) mod 17=i /\ offset (phase i j)/17=j.
Proof.
  intros I J. unfold phase. rewrite here,invert,(Nat.mul_comm 17 j).
  rewrite Nat.Div0.mod_add,Nat.div_add,Nat.mod_small,Nat.div_small by lia;lia.
Qed.
Lemma total x : accepts x <-> exists i j,i<17 /\ j<17 /\ phase i j=x.
Proof.
  split.
  - intro X. destruct (inside _ X) as [A B]. exists (offset x mod 17),(offset x/17).
    unfold phase. rewrite Nat.add_comm,<-Nat.div_mod by lia. split;[apply Nat.mod_upper_bound;lia|].
    split;[apply Nat.Div0.div_lt_upper_bound;lia|easy].
  - intros [i [j [I [J <-]]]]. apply coordinate;easy.
Qed.
Definition plan s := (forall x,s x=true -> accepts x) /\
  (forall x y,s x=true -> s y=true -> x<y -> x+17<=y).
Definition whole m := exists f g:Word,forall x,accepts x -> f x<m /\ g (f x)=x.
Definition known m := forall s,plan s ->
  exists f:Word,(forall x,s x=true -> f x<m) /\ names s f.

Lemma plain m : whole m <-> 289<=m.
Proof.
  split.
  - intros [f [g H]]. apply (fit _ _ (fun i=>f (shift i))).
    + intros i I;exact (proj1 (H _ (proj2 (here _) I))).
    + intros i j I J E. pose proof (proj2 (H _ (proj2 (here _) I))) as A.
      pose proof (proj2 (H _ (proj2 (here _) J))) as B. rewrite E in A. unfold shift in *;lia.
  - intro H. exists offset,shift. intros x X. destruct (inside _ X);split;easy || lia.
Qed.

Definition view (s:Plan) i := s (shift i).
Definition stage (s:Plan) x := (lo<=?x) && s (offset x).

Lemma downward s : plan s -> legal 289 17 (view s).
Proof.
  intros [P A]. split.
  - intros i I. apply here;apply P;easy.
  - intros i j I J L. specialize (A (shift i) (shift j) I J).
    unfold shift in A;lia.
Qed.
Lemma upward s : legal 289 17 s -> plan (stage s).
Proof.
  intros [P A]. split.
  - intros x E. unfold stage in E. rewrite andb_true_iff,Nat.leb_le in E.
    apply where_start. specialize (P _ (proj2 E)). unfold offset in P. rewrite range;lia.
  - intros x y E F L. unfold stage in *. rewrite andb_true_iff,Nat.leb_le in E,F.
    specialize (A _ _ (proj2 E) (proj2 F)). unfold offset in A;lia.
Qed.
Lemma stage_ok s i : stage s (shift i)=s i.
Proof.
  unfold stage. rewrite invert. rewrite (proj2 (Nat.leb_le lo (shift i)) ltac:(unfold shift;lia));easy.
Qed.
Lemma send_early f : early 289 17 f <->
    forall s,plan s -> names s (fun x=>f (offset x)).
Proof.
  split.
  - intros A s P. destruct (A _ (downward s P)) as [g G].
    exists (fun v=>shift (g v)). intros x X.
    destruct (inside x (proj1 P x X)) as [I J]. cbn beta.
    rewrite (G (offset x));[easy|]. unfold view. now rewrite J.
  - intros A s P. destruct (A _ (upward s P)) as [g G].
    exists (fun v=>offset (g v)). intros i I. specialize (G (shift i)).
    rewrite stage_ok,invert in G. cbn beta. rewrite G;[apply invert|easy].
Qed.
Lemma no_plan f g : complete 289 f g <->
  exists read:nat->nat->nat,forall x,accepts x -> read (f (offset x)) (g (offset x))=x.
Proof.
  split.
  - intros [d R]. exists (fun a b=>shift (d a b)). intros x X.
    destruct (inside x X) as [L A]. cbn beta. now rewrite R.
  - intros [d R]. exists (fun a b=>offset (d a b)). intros i I.
    specialize (R _ (proj2 (here _) I)). rewrite invert in R. cbn beta.
    rewrite R;apply invert.
Qed.

Lemma plan_price m : known m <-> 17<=m.
Proof.
  split.
  - intro H. set (s:=fun i=>(i<?289) && (i mod 17=?0)).
    assert (A:legal 289 17 s).
    { unfold legal,s. split.
      - intros i E;rewrite andb_true_iff,Nat.ltb_lt in E;easy.
      - intros i j E F L. rewrite andb_true_iff,Nat.ltb_lt,Nat.eqb_eq in E,F.
        pose proof (Nat.div_mod i 17 ltac:(lia)). pose proof (Nat.div_mod j 17 ltac:(lia)). lia. }
    destruct (H _ (upward s A)) as [f [B [g G]]].
    assert (I : forall i,i<17 -> stage s (shift (17*i))=true).
    { intros i L. rewrite stage_ok. unfold s. rewrite andb_true_iff,Nat.ltb_lt,Nat.eqb_eq.
      rewrite Nat.mul_comm,Nat.Div0.mod_mul;lia. }
    apply (fit _ _ (fun i=>f (shift (17*i)))).
    + intros i L;apply B,I;easy.
    + intros i j U V E.
      pose proof (G _ (I i U)) as Y. pose proof (G _ (I j V)) as Z. rewrite E in Y. unfold shift in *;lia.
  - intros M s P. exists (fun x=> offset x/17).
    destruct (divide 289 17 m 17 17 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [B [_ [A _]]].
    split.
    + intros x X. apply B;apply inside, P;easy.
    + apply (proj1 (send_early _) A _ P).
Qed.

Lemma bits b : (known (2^b) <-> 5<=b) /\ (whole (2^b) <-> 9<=b).
Proof.
  rewrite plan_price,plain. split;split;intro H.
  - destruct (le_dec 5 b);[easy|].
    pose proof (Nat.pow_le_mono_r 2 b 4 ltac:(lia) ltac:(lia));cbn in *;lia.
  - pose proof (Nat.pow_le_mono_r 2 5 b ltac:(lia) H);cbn in *;lia.
  - destruct (le_dec 9 b);[easy|].
    pose proof (Nat.pow_le_mono_r 2 b 8 ltac:(lia) ltac:(lia));cbn in *;lia.
  - pose proof (Nat.pow_le_mono_r 2 9 b ltac:(lia) H);cbn in *;lia.
Qed.

Definition physical s r f g :=
  (forall x,accepts x -> f (offset x)<s /\ g (offset x)<r) /\
  (forall a,plan a -> names a (fun x=>f (offset x))) /\
  (exists read:nat->nat->nat,forall x,accepts x -> read (f (offset x)) (g (offset x))=x).

Theorem translate s r f g :
  physical s r f g <-> works 289 17 s r f g.
Proof.
  unfold physical,works. rewrite <-send_early,<-no_plan. split.
  - intros [F H]. assert (K : forall i,i<289 -> f i<s /\ g i<r).
    { intros i I. specialize (F _ (proj2 (here _) I)). now rewrite invert in F. }
    split;[intros i I;apply K;easy|]. split;[intros i I;apply K;easy|easy].
  - intros [F [G H]]. split;[|easy].
    intros x X. destruct (inside _ X) as [L _]. split;auto.
Qed.

Definition two_pass a b := exists f g,physical (2^a) (2^b) f g.
Theorem price a b : two_pass a b <-> 5<=a /\ 9<=a+b.
Proof.
  assert (Y : two_pass a b <-> possible 289 17 (2^a) (2^b)).
  { split;intros [f [g H]];exists f,g;apply translate;easy. }
  rewrite Y,together,<-Nat.pow_add_r by lia.
  destruct (bits a) as [A _],(bits (a+b)) as [_ B]. rewrite plan_price in A. rewrite plain in B. lia.
Qed.
