From Stdlib Require Import ZArith List Bool Lia.
Require Import SevenDesk Damage Profiles Limits.
Import ListNotations.
Open Scope nat_scope.

Definition Ready k n m:=exists gs,Safe k n m gs.
Definition Build k n d:=exists gs,fits k gs /\ length gs=n /\ separates gs d.

Definition singles:list row := [ mark 1 (-1) 0 0;
  mark 1 0 (-1) 0;
  mark 1 0 0 (-1);
  mark 0 1 (-1) 0;
  mark 0 1 0 (-1);
  mark 0 0 1 (-1)].

Lemma singlesOK : Ready 1 6 5.
Proof.
  exists singles. split.
  - intros g h. cbn [singles In] in h.
    destruct h as [<-|[<-|[<-|[<-|[<-|[<-|bad]]]]]].
    + exists 1%Z,(-1)%Z,0%Z,0%Z. split;[unfold cheap;lia|reflexivity].
    + exists 1%Z,0%Z,(-1)%Z,0%Z. split;[unfold cheap;lia|reflexivity].
    + exists 1%Z,0%Z,0%Z,(-1)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 0%Z,1%Z,(-1)%Z,0%Z. split;[unfold cheap;lia|reflexivity].
    + exists 0%Z,1%Z,0%Z,(-1)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 0%Z,0%Z,1%Z,(-1)%Z. split;[unfold cheap;lia|reflexivity].
    + contradiction.
  - split;[reflexivity|]. intros i j ne. destruct i,j;first[contradiction|vm_compute;lia].
Qed.

Definition pairs:list row := [ mark 2 (-1) 0 (-1);
  mark 2 (-1) (-1) 0;
  mark 1 0 1 (-2);
  mark 1 (-1) 1 (-1);
  mark 1 (-1) (-1) 1;
  mark 0 1 1 (-2)].

Lemma pairsOK : Ready 2 6 2.
Proof.
  exists pairs. split.
  - intros g h. cbn [pairs In] in h.
    destruct h as [<-|[<-|[<-|[<-|[<-|[<-|bad]]]]]].
    + exists 2%Z,(-1)%Z,0%Z,(-1)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 2%Z,(-1)%Z,(-1)%Z,0%Z. split;[unfold cheap;lia|reflexivity].
    + exists 1%Z,0%Z,1%Z,(-2)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 1%Z,(-1)%Z,1%Z,(-1)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 1%Z,(-1)%Z,(-1)%Z,1%Z. split;[unfold cheap;lia|reflexivity].
    + exists 0%Z,1%Z,1%Z,(-2)%Z. split;[unfold cheap;lia|reflexivity].
    + contradiction.
  - split;[reflexivity|]. intros i j ne. destruct i,j;first[contradiction|vm_compute;lia].
Qed.

Definition cycleNine:list row := [ mark 3 0 (-1) (-2);
  mark 3 (-1) 0 (-2);
  mark 3 (-1) (-1) (-1);
  mark 3 (-1) (-2) 0;
  mark 2 1 (-1) (-2);
  mark 2 1 (-2) (-1);
  mark 2 (-2) 1 (-1);
  mark 1 1 1 (-3);
  mark 0 3 (-1) (-2)].

Lemma cycleNineOK : Ready 3 9 2.
Proof.
  exists cycleNine. split.
  - intros g h. cbn [cycleNine In] in h.
    destruct h as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|bad]]]]]]]]].
    + exists 3%Z,0%Z,(-1)%Z,(-2)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 3%Z,(-1)%Z,0%Z,(-2)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 3%Z,(-1)%Z,(-1)%Z,(-1)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 3%Z,(-1)%Z,(-2)%Z,0%Z. split;[unfold cheap;lia|reflexivity].
    + exists 2%Z,1%Z,(-1)%Z,(-2)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 2%Z,1%Z,(-2)%Z,(-1)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 2%Z,(-2)%Z,1%Z,(-1)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 1%Z,1%Z,1%Z,(-3)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 0%Z,3%Z,(-1)%Z,(-2)%Z. split;[unfold cheap;lia|reflexivity].
    + contradiction.
  - split;[reflexivity|]. intros i j ne. destruct i,j;first[contradiction|vm_compute;lia].
Qed.

Definition bonus:list row := [ mark 3 (-1) (-1) (-1);
  mark 2 (-2) 1 (-1);
  mark 1 1 1 (-3)].

Lemma bonusOK : Ready 3 3 1.
Proof.
  exists bonus. split.
  - intros g h. cbn [bonus In] in h.
    destruct h as [<-|[<-|[<-|bad]]].
    + exists 3%Z,(-1)%Z,(-1)%Z,(-1)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 2%Z,(-2)%Z,1%Z,(-1)%Z. split;[unfold cheap;lia|reflexivity].
    + exists 1%Z,1%Z,1%Z,(-3)%Z. split;[unfold cheap;lia|reflexivity].
    + contradiction.
  - split;[reflexivity|]. intros i j ne. destruct i,j;first[contradiction|vm_compute;lia].
Qed.

Definition totalRow:list row := [ mark 1 (-2) (-2) 3].

Lemma totalRowOK : Ready 4 1 0.
Proof.
  exists totalRow. split.
  - intros g h. cbn [totalRow In] in h.
    destruct h as [<-|bad].
    + exists 1%Z,(-2)%Z,(-2)%Z,3%Z. split;[unfold cheap;lia|reflexivity].
    + contradiction.
  - split;[reflexivity|]. intros i j ne. destruct i,j;first[contradiction|vm_compute;lia].
Qed.

Lemma empty k : Ready k 0 0.
Proof. exists []. split;[intros g h;contradiction|]. split;[reflexivity|intros;reflexivity]. Qed.

Lemma join k n m r s (l:Ready k n m)(h:Ready k r s) : Ready k (n+r) (m+s).
Proof.
 destruct l as [gs [ok [len a]]]. destruct h as [zs [ok' [len' b]]].
 exists(gs++zs). split.
 - intros g mem. apply in_app_iff in mem. destruct mem;[apply ok|apply ok'];assumption.
 - split;[rewrite length_app;lia|].
   intros i j ne.
   assert(add:forall l,lost i j (l++zs)=lost i j l+lost i j zs).
   { induction l;cbn [app lost];lia. }
   rewrite add. apply Nat.add_le_mono;auto.
Qed.

Lemma copies k n m (h:Ready k n m) a:Ready k (n*a) (m*a).
Proof.
 induction a;[rewrite !Nat.mul_0_r; apply empty|].
 rewrite !Nat.mul_succ_r. apply join;auto.
Qed.
Lemma trim k n m r d (h:Ready k n m)(len:r<=n)(budget:d+m<=r) : Build k r d.
Proof.
 destruct h as [l [u [v w]]].
 exists(firstn r l). split.
 - intros g p0. apply u. rewrite <-(firstn_skipn r l). apply in_or_app. auto.
 - split;[rewrite length_firstn,v,Nat.min_l;lia|].
   intros i j ne.
   assert(small:forall a gs,lost i j (firstn a gs)<=lost i j gs).
   { induction a;intros gs;[cbn;lia|]. destruct gs;[cbn;lia|].
     cbn [firstn lost]. specialize(IHa gs). lia. }
   pose proof(partition (firstn r l) i j)as eq.
   rewrite length_firstn,v,Nat.min_l in eq;try lia.
   pose proof(small r l). specialize(w i j ne). lia.
Qed.
Lemma spendMore k b n d (h:Build k n d)(room:k<=b) : Build b n d.
Proof.
 destruct h as [l [u [v w]]]. exists l. split;[|auto].
 intros g mem. destruct(u g mem)as [i [j [x [z [[a r] e]]]]].
 exists i,j,x,z. split;[unfold cheap;lia|exact e].
Qed.
Lemma lowerLoss k n d gs (a:fits k gs)(b:length gs=n)(h:separates gs d):
 d<=n /\ Safe k n (n-d) gs.
Proof.
 pose proof(h ab p ltac:(discriminate)). pose proof(partition gs ab p).
 split;[lia|]. split;[exact a|]. split;[exact b|]. intros i j ne.
 specialize(h i j ne). pose proof(partition gs i j). lia.
Qed.

Lemma extra k (lo:1<=k):Ready k 1 1.
Proof.
 exists[mark 1 (-1) 0 0]. split.
 - intros g [<-|u];[|contradiction]. exists 1%Z,(-1)%Z,0%Z,0%Z. split;[unfold cheap;lia|auto].
 - split;[reflexivity|]. intros i j ne;cbn [lost];unfold miss;destruct Z.eq_dec;lia.
Qed.
Lemma canTwo m:Ready 2 (6*(m/2)+m mod 2) m.
Proof.
 pose proof(join _ _ _ _ _ (copies _ _ _ pairsOK (m/2))
   (copies _ _ _ (extra 2 ltac:(lia)) (m mod 2)))as a.
 pose proof(halves m). rewrite Nat.mul_1_l in a. replace (2*(m/2)+m mod 2)with m in a by lia. exact a.
Qed.
Lemma canThree m: Ready 3 (9*(m/2)+3*(m mod 2)) m.
Proof.
 pose proof(join _ _ _ _ _ (copies _ _ _ cycleNineOK (m/2))
   (copies _ _ _ bonusOK (m mod 2)))as a.
 pose proof(halves m). replace (2*(m/2)+1*(m mod 2))with m in a by lia. exact a.
Qed.

Definition twoFee d:=d+2*((d+3)/4).
Definition threeFee d:=d+(d+6)/7+(d+4)/7.
Definition cost k d := if k<=?1 then 6*d else if k=?2 then twoFee d else if k=?3 then threeFee d else d.
Lemma division a b (h:0<b) : b*(a/b)+a mod b=a /\ a mod b<b.
Proof. pose proof(Nat.div_mod a b ltac:(lia)). pose proof(Nat.mod_upper_bound a b ltac:(lia)). lia. Qed.

Theorem two d n : Build 2 n d <->twoFee d<=n.
Proof.
 unfold twoFee. pose proof(halves(n-d)). pose proof(division (d+3) 4 ltac:(lia)).
 split.
 - intros [l [u [v w]]]. destruct(lowerLoss _ _ _ _ u v w)as [q s].
   pose proof(twoBound _ _ _ s). lia.
 - intro ok. eapply trim;[exact(canTwo(n-d))|lia|lia].
Qed.
Theorem three d n:Build 3 n d <->threeFee d<=n.
Proof.
 unfold threeFee. pose proof(halves(n-d)). pose proof(division (d+6) 7 ltac:(lia)).
 pose proof(division (d+4) 7 ltac:(lia)). split.
 - intros [l [u [v w]]]. destruct(lowerLoss _ _ _ _ u v w)as [q s].
   pose proof(threeBound _ _ _ s). lia.
 - intro ok. eapply trim;[exact(canThree(n-d))|lia|lia].
Qed.
Theorem single k d n (h:k<=1)(b:0<d):Build k n d <->0<k /\ 6*d<=n.
Proof.
 split.
 - intros [l [u [v w]]].
   pose proof(oneBound _ _ u h)as q.
   pose proof(w ab p ltac:(discriminate)). pose proof(w ac p ltac:(discriminate)).
   pose proof(w ad p ltac:(discriminate)). pose proof(w bc p ltac:(discriminate)).
   pose proof(w bd p ltac:(discriminate)). pose proof(w cd p ltac:(discriminate)).
   destruct k;[cbn in q;lia|]. replace (S k)with 1 in q by lia. lia.
 - intros [l r]. replace k with 1 by lia.
   eapply trim;[exact(join _ _ _ _ _ (copies _ _ _ singlesOK d)
      (copies _ _ _ (extra 1 ltac:(lia)) (n-6*d)))|lia|lia].
Qed.
Theorem large k d n (h:4<=k):Build k n d<->d<=n.
Proof.
 split.
 - intros [l [u [v w]]]. exact(proj1(lowerLoss _ _ _ _ u v w)).
 - intro b. eapply spendMore;[|exact h].
   eapply trim;[exact(copies _ _ _ totalRowOK n)|lia|lia].
Qed.
Theorem exactCost k d n (h:0<d):Build k n d <->0<k /\ cost k d<=n.
Proof.
 unfold cost. destruct(Nat.leb_spec0 k 1);[now apply single|].
 destruct(Nat.eqb_spec k 2)as [->|n2];[rewrite two;lia|].
 destruct(Nat.eqb_spec k 3)as [->|n3];[rewrite three;lia|].
 rewrite large by lia. lia.
Qed.

Theorem coincidence d (h:0<d):twoFee d=threeFee d <->d=3 \/ d=4.
Proof.
 unfold twoFee,threeFee. pose proof(division(d+3)4 ltac:(lia)).
 pose proof(division (d+6)7 ltac:(lia)). pose proof(division (d+4)7 ltac:(lia)). lia.
Qed.
