From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow Levels OneScale CloseMail.

Definition Tight : nat -> Row -> Row -> Prop :=
fun m r t => both (RangeOK lit m r) (both (RangeOK lit m t)
 (both (eqN (Keep lit r) (Keep lit t))
       (Near three (Second m r) (Second m t))))
.

Definition SpendLaw : Prop :=
allRows (fun u => allRows (fun v => allN (fun x => allN (fun y => implies (Near three u v) (implies (neN x y)
  (implies (eqN (hits v x) zero) (implies (eqN (hits v y) zero)
   (implies (leN three (Score x y u)) (both (eqN (Score x y u) three)
     (allN (fun z => implies (has z u) (either (eqN z x) (either (eqN z y) (has z v))))))))) )))))
.

Definition TipLaw : Prop :=
allN (fun m => allRows (fun t => allN (fun a => implies (ltN zero m) (implies (either (eqN a five) (eqN a (addN five two)))
  (implies (ltN (high t) a) (deny (has (times m a) (Second m t))))))))
.

Definition ThirdLaw : Prop :=
allN (fun m => allRows (fun t => allN (fun c => implies (ltN zero m) (implies (leN three c)
  (implies (ltN (high t) (Span c zero))
    (someN (fun x => both (has x (Strip lit m (Span c zero)))
      (both (ltN x (Shelf m c zero)) (deny (has x (Second m t)))))))))))
.

Definition MaxLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Tight m r t) (implies (ltN (high t) (high r))
  (leN (high r) four)))))
.

Theorem spend_law : SpendLaw.
Proof.
  intros u v x y h ne xx yy enough. pose proof (Overlap.double_law _ _ _ x y ne h) as up.
  unfold Score,neN,eqN,leN,zero,three,addN in *. split;[lia|].
  intros z mem.
  destruct (Nat.eq_dec z x)as [a|a];[left;exact a|]. right.
  destruct (Nat.eq_dec z y)as [b|b];[left;exact b|]. right.
  destruct (in_dec Nat.eq_dec z v)as [s|s];[exact s|].
  pose proof (proj2 (hit_yes u z) mem) as m. pose proof (hit_none v z s) as n.
  destruct h as [p [q [_ [l g]]]]. change (length q<=3)in l.
  pose proof (offset u v p q g x). pose proof (offset u v p q g y). pose proof (offset u v p q g z).
  assert (zq:In z q) by (apply hit_yes;lia).
  pose proof (cut_step _ _ zq)as f. pose proof (Permutation_length f)as lo. cbn [length] in lo.
  assert (eq:forall w,z<>w->hits q w=hits (eraseOne z q) w).
  { intros w d. unfold hits. rewrite (proj1 (Permutation_count_occ Nat.eq_dec _ _) f w).
    cbn [count_occ]. destruct (Nat.eq_dec z w);congruence. }
  pose proof (two_count (eraseOne z q) x y ne)as k. rewrite <- (eq x a),<- (eq y b)in k. lia.
Qed.

Theorem tip_law : TipLaw.
Proof.
  intros m t a hm choice sh mem.
  unfold has,Second,Sheet,useAll in mem. apply in_flat_map in mem.
  destruct mem as [b [hb p]]. destruct (proj1 (value_law _ _ _) p) as [i [l v]].
  pose proof (upper _ _ hb). unfold ltN,eqN,times,Weight,successor,minus,zero in *.
  assert (e:a=S i*(b-i)) by (apply Nat.mul_cancel_l with m;[lia|exact v]).
  change (a=5 \/ a=7) in choice.
  assert (S i=1 \/ S i=2 \/ 3<=S i) by lia.
  destruct H0 as [u|[u|u]];[rewrite u in e;lia|rewrite u in e;lia|].
  assert (b-i=1 \/ b-i=2 \/ 3<=b-i) by lia.
  destruct H0 as [g|[g|g]];[rewrite g in e;lia|rewrite g in e;lia|nia].
Qed.

Theorem third_law : ThirdLaw.
Proof.
  intros m t c hm hc sh.
  change (0<m)in hm. change (3<=c)in hc.
  assert (shape:Span c 0=c+c-1) by (unfold Span,addN,minus,one;lia).
  assert (defn:Shelf m c 0=m*(c*c)-m) by (unfold Shelf,Step,Crown,addN,minus,successor,times;rewrite Nat.add_0_r;lia).
  destruct (Nat.le_gt_cases c 4) as [small|large].
  - assert (choice:Span c 0=5 \/ Span c 0=7) by lia.
    exists (m*Span c 0). split;[exact (foot_law true m (Span c 0) ltac:(change (2<=Span c 0);lia))|].
    split;[|exact (tip_law _ _ _ hm choice sh)].
    change (m*Span c 0<Shelf m c 0). rewrite defn.
    assert (Span c 0+1<c*c)by nia. nia.
  - set (x:=m*((c-2)*(c+2))).
    assert (e:(c-2)*(c+2)+4=c*c) by (rewrite Nat.mul_sub_distr_r;nia).
    exists x. split.
    + apply (proj2 (value_law _ _ _)). exists (c-3). split;[unfold ltN,zero;lia|].
      change (x=m*(S (c-3)*(Span c 0-(c-3)))).
      replace (S (c-3))with (c-2)by lia. replace (Span c 0-(c-3))with (c+2)by lia. reflexivity.
    + split.
      * change (x<Shelf m c 0). rewrite defn. unfold x. nia.
      * intro mem. unfold has,Second,Sheet,useAll in mem. apply in_flat_map in mem.
        destruct mem as [b [hb v]].
        assert (l:b<Span c 0) by (pose proof (upper _ _ hb);change (high t<Span c 0)in sh;lia).
        assert (lo:x<=m*(c*(c-1))) by exact (shorter_law m c b x hc l v).
        assert (f:c*(c-1)<(c-2)*(c+2)) by (rewrite Nat.mul_sub_distr_l;nia).
        unfold x in lo. nia.
Qed.

Theorem max_law : MaxLaw.
Proof.
  intros m r t ok sh. change (high t<high r)in sh. change (high r<=4).
  destruct (Nat.le_gt_cases (high r) 4)as [p|p];[exact p|].
  assert (hm:0<m)by exact (proj1 (proj1 ok)).
  set (c:=(high r+1)/2). set (b:=high r+1-2*c).
  pose proof (mod2 (high r+1)).
  assert (hc:3<=c) by (unfold c;lia).
  assert (hb:b<=1)by(unfold b,c;lia).
  assert (e:high r=Span c b)by(unfold Span,b,c,addN,minus,one;lia).
  assert (ar:In (Span c b)r)by(rewrite <-e;apply high_in;destruct r;[change (0>4) in p|cbn];lia).
  set (top:=Crown m c b). set (j:=Shelf m c b).
  assert (ne:top<>j) by exact (separated _ _ _ hm hc hb).
  assert (le:j<=top)by(unfold j,Shelf,minus,top;lia).
  assert (miss:forall x,In x (Second m t)->x<j).
  { intros x mem. unfold Second,Sheet,useAll in mem. apply in_flat_map in mem.
    destruct mem as [a [ha z]].
    assert (lt:a<Span c b)by(pose proof (upper _ _ ha);lia).
    destruct (short_law m c b a _ hm ltac:(change (2<=c);lia) hb lt z)as [l g].
    change (x<=j)in l. destruct (Nat.eq_dec x j)as [f|f];[|lia].
    assert (c=2) by exact (proj1 (g f)). lia. }
  assert (a:hits (Second m t) top=0)by (apply hit_none;intro f;pose proof (miss _ f);lia).
  assert (k:hits (Second m t) j=0)by (apply hit_none;intro f;pose proof (miss _ f);lia).
  destruct (proj2 (block_law m c b hm ltac:(change (2<=c);lia) hb)) as [x y].
  assert (u:b+1<=hits (Second m r) top).
  { change (hits (Strip true m (Span c b)) top=S b) in x.
    pose proof (account true m _ r ar top). unfold Second,lit. lia. }
  assert (v:2<=hits (Second m r) j).
  { change (hits (Strip true m (Span c b)) j=2) in y.
    pose proof (account true m _ r ar j). unfold Second,lit. lia. }
  destruct (spend_law _ _ top j (proj2 (proj2 (proj2 ok))) ne a k
    ltac:(change (3<=hits (Second m r) top+hits (Second m r) j);lia)) as [ex rest].
  change (hits (Second m r) top+hits (Second m r) j=3)in ex.
  assert (zeroB:b=0) by lia.
  assert (rgt:high t<Span c 0)by (rewrite <- zeroB;lia).
  destruct (third_law m t c hm hc rgt)as [z [mem [l out]]].
  assert (mem2:In z (Second m r)).
  { unfold Second,Sheet,useAll. apply in_flat_map. exists (Span c b). split;[exact ar|rewrite zeroB;exact mem]. }
  assert (l':z<j)by(unfold j;rewrite zeroB;exact l).
  destruct (rest z mem2)as [f|[f|f]];[unfold eqN in f;lia|unfold eqN in f;lia|contradiction].
Qed.
