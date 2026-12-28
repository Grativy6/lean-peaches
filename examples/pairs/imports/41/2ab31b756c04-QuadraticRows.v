(* Room A. For each of the three starts, moving m steps of length three
   changes the reading by exactly as many factors of seven as m has. *)
From Stdlib Require Import ZArith Lia Arith List.
Require Import SmallRows.
Require OddArithmetic ShortPrice PolynomialRows RowScale SevenLamps.
Open Scope Z_scope.

Lemma gap m (pos:(0<m)%nat) :
  exists u p q w, u<>0 /\ Z.of_nat m=u*w /\ w mod 7<>0 /\
    (p-3*q) mod 7=0 /\ q mod 7<>0 /\ seq (3*m)=(1+u*p,u*q).
Proof.
  induction m as [m ih] using lt_wf_ind. destruct (Nat.eq_dec (m mod 7) 0) as [M|M].
  - apply Nat.Lcm0.mod_divide in M. destruct M as [j M]. subst m.
    destruct (ih j ltac:(lia) ltac:(lia)) as (u&p&q&w&hu&hw&nw&hp&hq&E).
    apply Z.mod_divide in hp;try lia. destruct hp as [r hp].
    replace p with (3*q+7*r) in E by lia.
    destruct (raise7 u q r) as (a&b&H).
    exists (7*u),(3*q+7*r+7*a),(q+7*b),w. repeat split.
    + lia.
    + rewrite Nat2Z.inj_mul,hw. change (Z.of_nat 7) with 7. ring.
    + exact nw.
    + apply Z.mod_divide;try lia. exists (r+a-3*b);ring.
    + rewrite (Z.mul_comm 7 b), Z_mod_plus_full. exact hq.
    + replace (3*(j*7))%nat with ((3*j)*7)%nat by lia.
      rewrite multiple,E. exact H.
  - pose proof (step_three m) as D. cbn zeta in D.
    assert (nw : Z.of_nat m mod 7<>0).
    { change 7 with (Z.of_nat 7). rewrite <- Nat2Z.inj_mod. lia. }
    destruct (seq (3*m)) as [a b]. cbn [fst snd] in D.
    exists 1,(a-1),b,(Z.of_nat m). destruct D as [D V]. repeat split;try lia.
    + intro F. rewrite Z.add_mod, F, Z.add_0_l, Z.mod_mod in V by lia. contradiction.
    + f_equal;ring.
Qed.

Lemma cancel7 a b (ok:a mod 7<>0) (H:(7|a*b)) : (7|b).
Proof.
  apply (Z.gauss 7 a b H). rewrite <- Z.gcd_mod by lia.
  pose proof (Z.mod_pos_bound a 7 ltac:(lia)).
  assert (a mod 7=1 \/ a mod 7=2 \/ a mod 7=3 \/
          a mod 7=4 \/ a mod 7=5 \/ a mod 7=6) as D by lia.
  destruct D as [D|[D|[D|[D|[D|D]]]]];rewrite D;reflexivity.
Qed.

Definition seven d := 7^Z.of_nat d.
Lemma strip d a b (ok:a mod 7<>0) : (seven d | b*a) <-> (seven d | b).
Proof.
  split;[|intro H;now apply Z.divide_mul_l].
  revert b. induction d as [|d ih]; intros b H.
  - apply Z.divide_1_l.
  - replace (seven (S d)) with (7*seven d) in *
      by (unfold seven;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
    destruct H as [v H].
    assert (D : (7|a*b)) by (exists (v*seven d);nia).
    destruct (cancel7 _ _ ok D) as [c C]. subst b.
    destruct (ih c ltac:(exists v;nia)) as [w W]. exists w. nia.
Qed.

Lemma direction t : (fst (seq t)+4*snd (seq t)) mod 7 <> 0.
Proof.
  induction t as [|t ih]; [discriminate|].
  cbn [seq]. destruct (seq t) as [a b]. unfold step. cbn [fst snd] in *.
  intro E. apply Z.mod_divide in E;try lia.
  assert (D : (7|4*(a+4*b))) by (destruct E as [r H];exists (r+2*b);lia).
  apply ih. apply Z.mod_divide;try lia. apply (cancel7 4 _ ltac:(discriminate) D).
Qed.

Definition delta t m := snd (seq (t+3*m))-snd (seq t).
Lemma witness t m (pos:(0<m)%nat) :
  exists u w z, u<>0 /\ Z.of_nat m=u*w /\ delta t m=u*z /\
    w mod 7<>0 /\ z mod 7<>0.
Proof.
  destruct (gap m pos) as (u&p&q&w&hu&hw&nw&hp&hq&E).
  unfold delta. rewrite combine,E. pose proof (direction t) as D.
  destruct (seq t) as [a b]. unfold times. cbn [fst snd] in *.
  exists u,w,(a*q+b*p+b*q). repeat split;try assumption;[ring|].
  intro F. apply Z.mod_divide in hp,F;try lia.
  assert (G:(7|(a+4*b)*q)).
  { destruct hp as [r R],F as [s S]. exists (s-b*r);nia. }
  apply hq. apply Z.mod_divide;try lia. exact (cancel7 _ _ D G).
Qed.

Theorem same_depth t m d : (seven d | delta t m) <-> (seven d | Z.of_nat m).
Proof.
  destruct m as [|m].
  - unfold delta. rewrite Nat.add_0_r,Z.sub_diag. reflexivity.
  - destruct (witness t (S m) ltac:(lia)) as (u&w&z&hu&hw&hz&nw&nz).
    rewrite hw,hz,strip,strip; tauto.
Qed.

Theorem no_repeat t m (pos:(0<m)%nat) : snd (seq (t+3*m))<>snd (seq t).
Proof.
  destruct (witness t m pos) as (u&w&z&hu&hw&hz&nw&nz).
  assert (z<>0) by (intro Z;subst z;contradiction nz;reflexivity).
  unfold delta in hz. nia.
Qed.

Lemma roots_minus_one e : snd (seq e)= -1 ->
  e=3%nat \/ e=5%nat \/ e=13%nat.
Proof.
  intro H. destruct (Nat.le_gt_cases e 13) as [L|L].
  - do 14 (destruct e as [|e];[first [discriminate H|lia]|]). lia.
  - pose proof (Nat.div_mod e 3 ltac:(lia)) as J.
    pose proof (Nat.mod_upper_bound e 3 ltac:(lia)) as K.
    assert (R:(e mod 3=0 \/ e mod 3=1 \/ e mod 3=2)%nat) by lia.
    destruct R as [R|[R|R]].
    + pose proof (no_repeat 3 (e/3-1) ltac:(lia)) as G.
      replace (3+3*(e/3-1))%nat with e in G by lia. contradiction.
    + pose proof (no_repeat 13 (e/3-4) ltac:(lia)) as G.
      replace (13+3*(e/3-4))%nat with e in G by lia. contradiction.
    + pose proof (no_repeat 5 (e/3-1) ltac:(lia)) as G.
      replace (5+3*(e/3-1))%nat with e in G by lia. contradiction.
Qed.

Lemma quadratic n : 2*Z.of_nat (RowScale.ways n 2)=
  Z.of_nat n*(Z.of_nat n+1)+2.
Proof.
  pose proof (PolynomialRows.poly_eq n 2) as G.
  change ((Z.of_nat n-1)*((Z.of_nat n-0)*1)+2*((Z.of_nat n-0)*1+1*1)
    =2*Z.of_nat (RowScale.ways n 2)) in G. rewrite <- G. ring.
Qed.

Lemma sign e x (E:x*(x+1)+2=two e) :
  snd (seq e)=1 \/ snd (seq e)= -1.
Proof.
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)).
  destruct (Z.eq_dec (x mod 2) 0) as [D|D].
  - assert (O:(x+1) mod 2=1).
    { rewrite Z.add_mod,D by lia. reflexivity. }
    destruct (descent e x 1 O ltac:(nia)) as [Q|Q];rewrite Q;[left|right];reflexivity.
  - assert (O:(-x-1+1) mod 2=1).
    { pose proof (Z.div_mod x 2 ltac:(lia)). symmetry.
      apply Z.mod_unique with (q:= -(x/2)-1); lia. }
    destruct (descent e (-x-1) 1 O ltac:(nia)) as [Q|Q];rewrite Q;[left|right];reflexivity.
Qed.

Lemma two_shape x e (big:3<=x) (E:x*(x+1)+2=two e) : x=5 \/ x=90.
Proof.
  pose proof (Nat.div_mod e 2 ltac:(lia)) as J.
  pose proof (Nat.mod_upper_bound e 2 ltac:(lia)) as K.
  destruct (Nat.eq_dec (e mod 2) 0) as [D|D].
  - replace e with (e/2+e/2)%nat in E by lia.
    unfold two in E. rewrite Nat2Z.inj_add,Z.pow_add_r in E by lia.
    pose proof (PolynomialRows.positive (e/2)) as P. unfold PolynomialRows.bits in P.
    set (y:=2*2^Z.of_nat (e/2)).
    assert (Y : (2*x+1)*(2*x+1)+7=y*y) by (unfold y;nia).
    assert (0<y) by (unfold y;nia).
    destruct (Z_le_gt_dec y (2*x+1)); nia.
  - assert (L:(3<=e)%nat).
    { destruct e as [|[|[|e]]];try lia. change (x*(x+1)+2=2) in E. nia. }
    destruct (sign _ _ E) as [S|S].
    + destruct (odd_index (e/2-1)) as [_ V].
      replace (2*(e/2-1)+3)%nat with e in V by lia. rewrite S in V. discriminate.
    + destruct (roots_minus_one e S) as [R|[R|R]];subst e.
      * change (x*(x+1)+2=8) in E. nia.
      * change (x*(x+1)+2=32) in E. left. nia.
      * change (x*(x+1)+2=8192) in E. right. nia.
Qed.

Theorem two_iff n : SevenLamps.widthCost n 2 <-> n=5%nat \/ n=90%nat.
Proof.
  rewrite (SevenLamps.power_law n 2%nat). unfold SevenLamps.full. split.
  - intros [L [b V]]. pose proof (quadratic n) as E. rewrite V in E.
    unfold OddArithmetic.power in E. rewrite Nat2Z.inj_pow in E.
    assert (Q: Z.of_nat n*(Z.of_nat n+1)+2=two (S b)) by (rewrite succ_two;exact (eq_sym E)).
    destruct (two_shape (Z.of_nat n) (S b) ltac:(lia) Q);lia.
  - intros [N|N];subst n.
    + exact (RowScale.halfway 2).
    + split;[lia|]. exists 12%nat. apply Nat2Z.inj. rewrite <- SevenLamps.read_count.
      vm_compute. reflexivity.
Qed.

Theorem three_iff n : SevenLamps.widthCost n 3 <-> n=7%nat \/ n=23%nat.
Proof.
  split.
  - intro W. pose proof (proj1 (SevenLamps.power_law n 3%nat) W) as H.
    destruct (ShortPrice.half_count n 3 H) as [L _].
    destruct (RowScale.limit 1 4 ltac:(lia) ltac:(intros; exists 1%nat;reflexivity) n H)
      as [q E]. change (24=q*(S n))%nat in E.
    assert (D:(q=1 \/ q=2 \/ q=3)%nat) by nia.
    destruct D as [D|[D|D]];subst q;try lia.
    assert (n=11%nat) by lia. subst n. vm_compute in W. discriminate.
  - intros [N|N];subst n;vm_compute;reflexivity.
Qed.
