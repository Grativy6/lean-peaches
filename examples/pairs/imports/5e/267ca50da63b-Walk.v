From Stdlib Require Import Arith ZArith Lia.
Require Import ForkModel Minima ForkTail FixedCosts MoveTriple ReadIndex
    Triples DigitPair Routes.
Open Scope nat_scope.

Inductive verdict := missing | parted | waiting.
Definition value g w v := match v with missing=>g | parted=>0 | waiting=>w end.
Definition children k s y a b :=
    mark k (child y s 0) (S s) a /\ mark k (child y s 1) (S s) b.
Inductive watch k : nat->Z->nat->verdict->Prop :=
| end_at s y : watch k s y 0 waiting
| lose s y t : children k s y 0 0 -> watch k s y (S t) missing
| divide s y t : children k s y 1 1 -> watch k s y (S t) parted
| west s y t v : children k s y 2 0 -> watch k (S s) (child y s 0) t v ->
    watch k s y (S t) v
| east s y t v : children k s y 0 2 -> watch k (S s) (child y s 1) t v ->
    watch k s y (S t) v.

Lemma child_unique k s y a b c d :
  children k s y a b -> children k s y c d -> a=c /\ b=d.
Proof.
  intros [U V] [X Y]. unfold mark,index in *.
  pose proof (unique _ _ _ U X). pose proof (unique _ _ _ V Y). lia.
Qed.

Lemma single k s y t u v : watch k s y t u -> watch k s y t v -> u=v.
Proof.
  intro H;revert v. induction H;intros z Z0;inversion Z0;subst;try easy;
    match goal with
    | A:children _ _ _ ?m ?n, B:children _ _ _ ?p ?q |- _ =>
        pose proof (child_unique _ _ _ _ _ _ _ A B)
    end;try lia;auto.
Qed.

Fixpoint sum n (f:nat->nat) :=
   match n with O=>0 | S m=>sum m f+f m end.
Definition charge k s y t g w z := exists v, watch k s y t v /\ z=value g w v.
Definition pays b s y t g w f := forall i,i<4^t ->
    charge (append b s i) s y t g w (f i).
Definition budget b s y t g w z := exists f,pays b s y t g w f /\ sum (4^t) f=z.
Lemma sum_eq n f g : (forall i,i<n -> f i=g i) -> sum n f=sum n g.
Proof.
  induction n;intro H;[easy|]. cbn [sum]. rewrite IHn,H;auto.
Qed.
Lemma bill_unique b s y t g w a c :
    budget b s y t g w a -> budget b s y t g w c -> a=c.
Proof.
  intros [f [F <-]] [h [H <-]]. apply sum_eq. intros i I.
  destruct (F i I) as [u [U E]],(H i I) as [v [V K]].
  rewrite E,K,(single _ _ _ _ _ _ U V). easy.
Qed.

Lemma remaining b s y g w : budget b s y 0 g w w.
Proof.
  exists (fun _=>w). split;[intros i _;exists waiting;split;[constructor|easy]|easy].
Qed.
Definition side_bill b s y t g w z := exists f,
   (forall j,j<4^t -> charge (append b (S s) j) s y (S t) g w (f j)) /\
   sum (4^t) f=z.

Definition weave (f h p q:nat->nat) n :=
   let g:=match n mod 4 with 0=>f | 1=>h | 2=>p | _=>q end in g (n/4).
Lemma knit f h p q j i : i<4 ->
    weave f h p q (i+4*j) =
      (match i with 0=>f | 1=>h | 2=>p | _=>q end) j.
Proof.
  intro I. unfold weave. rewrite Nat.mul_comm,Nat.Div0.mod_add,Nat.mod_small by lia.
  replace ((i+j*4)/4) with j by (apply (Nat.div_unique _ _ _ i);lia). easy.
Qed.
Lemma sum_weave n f h p q :
    sum (n*4) (weave f h p q) = sum n f+sum n h+sum n p+sum n q.
Proof.
  induction n as [|n H];[easy|]. rewrite Nat.mul_succ_l.
  replace (n*4+4) with (S (S (S (S (n*4))))) by lia.
  cbn [sum]. rewrite H.
  assert (G:forall i,i<4 -> weave f h p q (i+n*4) =
    match i with 0=>f n | 1=>h n | 2=>p n | _=>q n end).
  { intros i I. rewrite Nat.mul_comm,knit by lia.
    destruct i as [|[|[|i]]];easy. }
  pose proof (G 0 ltac:(lia)). pose proof (G 1 ltac:(lia)).
  pose proof (G 2 ltac:(lia)). pose proof (G 3 ltac:(lia)). cbn [Nat.add] in *. lia.
Qed.
Lemma four b s y t g w z :
   (forall i,i<4 -> side_bill (append b s i) s y t g w (z i)) ->
   budget b s y (S t) g w (z 0+z 1+z 2+z 3).
Proof.
  intro A. destruct (A 0 ltac:(lia)) as [f [F E]],
                     (A 1 ltac:(lia)) as [h [H J]],
                     (A 2 ltac:(lia)) as [p [P K]],
                     (A 3 ltac:(lia)) as [q [Q L]].
  exists (weave f h p q). split.
  - intros u U. rewrite Nat.pow_succ_r' in U.
    pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as M.
    assert (D:u/4<4^t) by (pose proof (Nat.div_mod_eq u 4);lia).
    set (i:=u mod 4) in *. set (j:=u/4) in *.
    replace u with (i+4*j) by (unfold i,j;pose proof (Nat.div_mod_eq u 4);lia).
    rewrite <-append_more,knit by lia.
    destruct i as [|[|[|[|i]]]];try lia;auto.
  - rewrite Nat.pow_succ_r',Nat.mul_comm,sum_weave;lia.
Qed.
