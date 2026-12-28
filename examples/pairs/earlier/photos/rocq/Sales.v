From Stdlib Require Import Arith Lia Bool.
Require Import TwoCovers ThreeCovers Tally.
Definition other s a i j:=negb (Sale s j i=?Sale s a i).
Definition away (p:Mask) a j:=p j && negb (j=?a).
Definition rivals (p:Mask) s a i j:=p j && other s a i j.
Definition matchesAt (p:Mask) s a i j:=p j && negb (other s a i j).
Definition diff m p s a i:=Width m (rivals p s a i).
Definition safe m h s a p := forall i,i<=m -> h<=diff m p s a i.
Definition strong m h s a p :=
 safe m h s a p /\ forall i,i<=m -> h<=Width m (matchesAt p s a i).
Lemma apart m p s a i : diff m p s a i+Width m (matchesAt p s a i)=Width m p.
Proof.
 unfold diff. change (sum m (entries (rivals p s a i))+sum m (entries (matchesAt p s a i))=sum m (entries p)).
 rewrite <-sum_add. apply equal. intros j _. unfold entries,rivals,matchesAt.
 destruct (p j),(other s a i j);reflexivity.
Qed.

Ltac parityH z:=
 let d:=fresh "div" in let b:=fresh "rem" in
 pose proof (Nat.div_mod z 2 ltac:(lia)) as d;
 pose proof (Nat.mod_upper_bound z 2 ltac:(lia)) as b.
Lemma sale_side s a i j :
 asN (other s a i j)=
   (if i<=?j then (if i<=?a then (a+j)mod 2 else (1+a+j)mod 2)
    else (if i<=?a then (1+a+j)mod 2 else (a+j)mod 2)).
Proof.
 unfold other,Sale,asN,parity,plus,passed.
 destruct (i<=?j),(i<=?a);
 match goal with |- (if negb (?x mod 2 =? ?y mod 2) then _ else _) = ?z mod 2 =>
    parityH x;parityH y;parityH z;
    destruct (Nat.eqb_spec (x mod 2) (y mod 2));cbn [negb];lia end.
Qed.
Lemma neighbor s a j :
 asN (other s a a j)+asN (other s a (S a) j)=if j=?a then 0 else 1.
Proof.
 rewrite !sale_side. destruct (Nat.leb_spec a j),(Nat.leb_spec a a),
   (Nat.leb_spec (S a) j),(Nat.leb_spec (S a) a),(Nat.eqb_spec j a);
   try lia;parityH (a+j);parityH (1+a+j);lia.
Qed.
Lemma two_sides m p s a :
 diff m p s a a + diff m p s a (S a)=Width m (away p a).
Proof.
 change (sum m (entries (rivals p s a a))+sum m (entries (rivals p s a (S a)))=
  sum m (entries (away p a))). rewrite <-sum_add. apply equal. intros j _.
 unfold entries,rivals,away. destruct (p j);[cbn [andb]|reflexivity].
 rewrite neighbor. destruct (j=?a);reflexivity.
Qed.
Theorem missing m h s a p : a<m -> safe m h s a p -> 2*h<=Width m (away p a).
Proof.
 intros I H. rewrite <-(two_sides m p s a). pose proof (H (S a) I). specialize (H a ltac:(lia)). lia.
Qed.
Lemma step_other s j i : 0<i ->
 asN (other s 0 (S i) j)+(if i mod 2=?0 then mark i j else 0)=
 asN (other s 0 i j)+(if i mod 2=?1 then mark i j else 0).
Proof.
 intro I. rewrite !sale_side.
 unfold mark. rewrite (proj2 (Nat.leb_gt i 0) I),(proj2 (Nat.leb_gt (S i) 0) ltac:(lia)).
 destruct (Nat.eqb_spec j i) as [E|E].
 - subst j. destruct (Nat.leb_spec (S i) i),(Nat.leb_spec i i),
     (Nat.eqb_spec (i mod 2) 0),(Nat.eqb_spec (i mod 2) 1);try lia;
     parityH (0+i);parityH (1+0+i);parityH i;lia.
 - destruct (Nat.leb_spec (S i) j),(Nat.leb_spec i j),
     (Nat.eqb_spec (i mod 2) 0),(Nat.eqb_spec (i mod 2) 1);lia.
Qed.
Lemma lift m i v (p:Mask) : i<m ->
 (if i mod 2=?v then asN (p i) else 0) =
 sum m (fun j=>if i mod 2=?v then if p j then mark i j else 0 else 0).
Proof.
 intro L. destruct (i mod 2=?v);[|rewrite const;lia].
 transitivity (sum m (fun j=>if p i then mark i j else 0)).
 - destruct (p i);[rewrite at_mark,(proj2 (Nat.ltb_lt _ _) L)|rewrite const];cbn [asN];lia.
 - apply equal. intros j _. unfold mark. destruct (Nat.eqb_spec j i);[subst|destruct (p i),(p j)];auto.
Qed.
Theorem move m s i p : 0<i -> i<m ->
 diff m p s 0 (S i)+(if i mod 2=?0 then asN (p i) else 0)=
 diff m p s 0 i+(if i mod 2=?1 then asN (p i) else 0).
Proof.
 intros I L. rewrite (lift m i 0 p L),(lift m i 1 p L).
 unfold diff,Width. fold sum. rewrite <-!sum_add.
 apply equal. intros j _. unfold rivals. destruct (p j);cbn [andb].
 - apply step_other;auto.
 - destruct (i mod 2=?0),(i mod 2=?1);auto.
Qed.
