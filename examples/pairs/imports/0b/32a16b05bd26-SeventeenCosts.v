From Stdlib Require Import Arith ZArith Bool List Lia PeanoNat.
Require Import PolynomialRows Pinch Track PascalJet Cell Gate Inspect.
Require RowScale.
Import ListNotations.
Open Scope Z_scope.

Definition amount x := poly 17 (Z.max 0 (16*x-1)) / fact 17.
Definition zeros x (d:nat) := (bits d|amount x).
Definition capped x := 1<x /\ x mod 2=1 /\ x<=765765.
Definition factor x := 1<x /\ (x|765765).
Definition rulesOut (p:Z->Prop) d := forall x,p x -> ~zeros x d.

Lemma read_sum x n : Z.of_nat n=Z.max 0 (16*x-1) -> amount x=Sums n 17.
Proof.
 intro h. unfold amount,Sums. rewrite <-h,poly_eq.
 symmetry. apply Z.div_unique_exact;[vm_compute;discriminate|auto].
Qed.

Lemma last_factor : zeros 385 11.
Proof. unfold zeros. apply zero_test. vm_compute. reflexivity. Qed.
Lemma last_cap : zeros 161793 24.
Proof. unfold zeros. apply zero_test. vm_compute. reflexivity. Qed.
Lemma witness_cap : zeros 1210369 25.
Proof. unfold zeros. apply zero_test. vm_compute. reflexivity. Qed.

(* Two short tests from the same 15-coefficient computation. *)
Definition rising P :=
  match value P with
  | _::b::xs=> top_check 16 6 10 b xs &&
        (low 10 (den P+high 6 (4*b)*591)=?0)
  | _=>false
  end.
Definition rejected P :=
  match value P with
  | a::b::xs=>stop 16 17 6 a b xs
  | _=>false
  end.

Lemma up_test : rising (warm 16 16 1 17)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma out_test : rejected (warm 16 16 3 17)=true.
Proof. vm_compute. reflexivity. Qed.

Lemma at_value c x z g D : 1<x -> x=c+4*z ->
  (forall n t,Z.of_nat (S n)=16*(c+t) -> g t=D*Sums n 17) ->
  g (4*z)=D*amount x.
Proof.
 intros p e eq. pose (n:=Z.to_nat (16*x-1)).
 assert (a:Z.of_nat n=16*x-1) by (unfold n;rewrite Z2Nat.id by lia;auto).
 rewrite (read_sum x n ltac:(lia)). apply eq. lia.
Qed.

Lemma other P x z : 1<x -> x=3+4*z -> valid 16 16 3 17 P ->
  rejected P=true -> ~zeros x 6.
Proof.
 intros h e [D [f [g [_ [_ [tr u]]]]]] test hit.
 unfold rejected in test. destruct (value P) as [|a [|b xs]];try discriminate.
 unfold stop in test. rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq,Z.eqb_eq in test.
 apply (constant _ _ _ _ _ 6 tr ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(tauto) z).
 rewrite (at_value _ _ _ _ D h e (fun n t a=>proj2 (u _ _ a))).
 apply Z.divide_mul_r. exact hit.
Qed.

Lemma anchor P x z : 1<x -> x=1+4*z -> valid 16 16 1 17 P -> rising P=true ->
  exists g D l,tangent 6 l g /\ g 0=bits (6+9)*D /\
              (bits 10|D+l*591) /\ g (4*z)=D*amount x.
Proof.
 intros h e [D [f [g [agreement [_ [tr u]]]]]] test.
 unfold rising in test. destruct (value P) as [|a [|b xs]];try discriminate.
 rewrite andb_true_iff,Z.eqb_eq in test. destruct test as [t q].
 destruct (top_ok _ _ _ _ _ _ _ tr t) as [_ [_ [l [tg p]]]].
 exists g,D,l. split;[auto|]. split.
 - destruct (u 15%nat 0 eq_refl) as [_ eq]. rewrite eq,saturated by lia. apply Z.mul_comm.
 - split;[|apply (at_value 1 _ _ _ _ h e);intros;apply u;auto].
   apply zero_test in q.
   pose proof (plus 10 _ _ _ _ (Track.lower 16 10 _ _ ltac:(lia) agreement) (weight _ _ _ 591 p)) as add.
   unfold agrees in add. replace (D+l*591) with
    (D+591*l-(den P+591*high 6 (4*b))+(den P+high 6 (4*b)*591)) by ring.
   apply Z.divide_add_r;assumption.
Qed.

Lemma cell_one x d : 1<x -> x mod 2=1 -> (6<=d)%nat -> zeros x d ->
  exists z,x=1+4*z /\ exists g D l,tangent 6 l g /\
  g 0=bits (6+9)*D /\ (bits 10|D+l*591) /\ (bits d|g (4*z)).
Proof.
 intros h o le hit. pose proof (Z.div_mod x 4 ltac:(lia)).
 pose proof (Z.div_mod x 2 ltac:(lia)). pose proof (Z.mod_pos_bound x 4 ltac:(lia)).
 assert (x mod 4=1 \/ x mod 4=3) as [a|a] by lia.
 - assert (e:x=1+4*(x/4)) by lia.
   destruct (anchor _ _ _ h e (warm_ok _ _ _ _) up_test) as [g [D [l [tg [eq [p v]]]]]].
   exists (x/4). split;[auto|]. exists g,D,l. split; [assumption|]. split; [assumption|]. split; [assumption|].
   rewrite v. apply Z.divide_mul_r;auto.
 - exfalso. apply (other _ x (x/4) h ltac:(lia) (warm_ok _ _ _ _) out_test).
   exact (drop _ _ _ le hit).
Qed.

Lemma pin12 x : 1<x -> x mod 2=1 -> zeros x 12 -> x mod 256=1.
Proof.
 intros h o z12. destruct (cell_one x 12 h o ltac:(lia) z12) as [z [eq [g [D [l [tg [p [_ v]]]]]]]].
 assert (a:(bits (6+6)|g 0)) by (rewrite p;apply Z.divide_mul_l,depth_le;lia).
 destruct (forced 6 l g z 6 tg a v) as [j s]. change (z=j*64) in s.
 replace x with (1+j*256) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma pin25 x : 1<x -> x mod 2=1 -> zeros x 25 -> x mod 2097152=1210369.
Proof.
 intros h o z25. destruct (cell_one x 25 h o ltac:(lia) z25) as [z [eq [g [D [l [tg [p [s v]]]]]]]].
 destruct (lift_digit 6 l g z 9 D 10 591 tg p v ltac:(lia) s) as [t [a [j b]]].
 change (z=512*t) in a. change (t-591=j*1024) in b.
 replace x with (1210369+j*2097152) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma seven x y : 1<x -> x*y=765765 -> x mod 256=1 -> False.
Proof.
 intros h eq modx. pose proof (Z.div_mod x 256 ltac:(lia)) as xdiv.
 assert (mody:y mod 256=69).
 { assert (same:x*y=y+(x/256*y)*256) by nia.
   rewrite <- (Z.mod_add y (x/256*y) 256 ltac:(lia)),<-same,eq. reflexivity. }
 pose proof (Z.div_mod y 256 ltac:(lia)).
 assert (yp:0<y) by nia.
 destruct (Z_le_gt_dec x 875).
 - assert (div:765765 mod x=0) by (rewrite <-eq,Z.mul_comm;apply Z.mod_mul;lia).
   assert (x=257 \/ x=513 \/ x=769) as [e|[e|e]] by lia;rewrite e in div;vm_compute in div;discriminate.
 - assert (y<=875) by nia.
   assert (div:765765 mod y=0) by (rewrite <-eq;apply Z.mod_mul;lia).
   assert (y=69 \/ y=325 \/ y=581 \/ y=837) as [e|[e|[e|e]]] by lia;
     rewrite e in div;vm_compute in div;discriminate.
Qed.

Lemma size_price d : rulesOut capped d <-> (25<=d)%nat.
Proof.
 split.
 - intro rule. destruct (le_dec 25 d);[auto|exfalso].
   apply (rule 161793); [unfold capped;split; [lia|split; [reflexivity|lia]]|].
   exact (drop d 24 _ ltac:(lia) last_cap).
 - intros h x [a [o hi]] u. pose proof (pin25 x a o (drop _ _ _ h u)) as p.
   rewrite Z.mod_small in p by lia. lia.
Qed.
Lemma factor_price d : rulesOut factor d <-> (12<=d)%nat.
Proof.
 split.
 - intro rule. destruct (le_dec 12 d);[auto|exfalso].
   apply (rule 385); [split; [lia|exists 1989;reflexivity]|].
   exact (drop d 11 _ ltac:(lia) last_factor).
 - intros h x [a [y e]] u. assert (o:x mod 2=1).
   { pose proof (Z.mod_pos_bound x 2 ltac:(lia)).
     pose proof (Z.div_mod x 2 ltac:(lia)).
     destruct (Z.eq_dec (x mod 2) 0);[|lia].
     assert (765765=2*(y*(x/2))) by nia. lia. }
   exact (seven x y a ltac:(nia) (pin12 x a o (drop _ _ _ h u))).
Qed.
