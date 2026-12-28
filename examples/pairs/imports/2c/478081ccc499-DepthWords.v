(* The input to this check is the ordinary calibration from the split
   analysis. The separate Lean derivation connects it to polynomial loss.
   Z is used here so the 76-bit masks stay in binary notation. *)
From Stdlib Require Import List Arith ZArith Lia Bool.
Import ListNotations.
Open Scope Z_scope.
Definition size (b:nat) := 2^Z.of_nat b.
Definition code := (nat*nat*Z)%type.
Definition book : list code := [
  (8%nat,9%nat,187);
  (8%nat,9%nat,206);
  (8%nat,9%nat,315);
  (8%nat,9%nat,334);
  (9%nat,11%nat,1102);
  (9%nat,11%nat,1614);
  (9%nat,10%nat,571);
  (10%nat,13%nat,78);
  (10%nat,13%nat,6222);
  (11%nat,15%nat,10318);
  (11%nat,15%nat,18510);
  (12%nat,17%nat,26702);
  (12%nat,17%nat,59470);
  (13%nat,18%nat,125006);
  (70%nat,76%nat,26589047229808068520014);
  (70%nat,76%nat,45478513161286649374798);
  (70%nat,76%nat,64367979092765230229582);
  (72%nat,74%nat,1745151667409802762299);
  (72%nat,74%nat,6467518150279447975995);
  (72%nat,74%nat,15912251116018738403387)].
Definition whenAt (a:code) := fst (fst a).
Definition width (a:code) := snd (fst a).
Definition tail (a:code) := snd a.
Definition hits (x:Z) a := (x mod size (width a) =? tail a).
Definition marked x q := existsb (fun a=>andb (Nat.eqb (whenAt a) q) (hits x a)) book.
Definition tag x q := if marked x q then 2%nat else 0%nat.

Lemma small r s : (r<=s)%nat -> (size r|size s).
Proof.
  intro L. replace s with (r+(s-r))%nat by lia. unfold size.
  rewrite Nat2Z.inj_add,Z.pow_add_r by lia. apply Z.divide_factor_l.
Qed.

Lemma less x y r s : (r<=s)%nat -> x mod size s=y mod size s ->
  x mod size r=y mod size r.
Proof.
  intros H C. rewrite <- (Z.mod_mod_divide x _ _ (small _ _ H)),C.
  now apply Z.mod_mod_divide,small.
Qed.

Lemma bounded : forallb (fun a=>Nat.leb (width a) 76) book=true.
Proof. vm_compute. reflexivity. Qed.

Lemma determine x y : x mod size 76=y mod size 76 -> forall q,tag x q=tag y q.
Proof.
  intro E. intro q. unfold tag,marked.
  assert (T: forall a,In a book -> hits x a=hits y a).
  { intros a A. unfold hits. pose proof bounded as P.
    rewrite forallb_forall in P. specialize (P a A). apply Nat.leb_le in P.
    now rewrite (less _ _ _ _ P E). }
  enough (marked x q=marked y q) by (unfold marked in H; now rewrite H).
  unfold marked. apply eq_true_iff_eq.
  rewrite !existsb_exists. split;intros [a [A U]];exists a;split;[easy| |easy|];
    [now rewrite <-(T a A)|now rewrite (T a A)].
Qed.

Definition gate x :=
   ((x mod 128=?59) || (x mod 128=?78)) &&
   ((x/128 mod 4=?1) || (x/128 mod 4=?2)).
Definition late_even x :=
   (x mod size 74=?7699581298329487665230) &&
   negb (x mod size 76=?7699581298329487665230).
Definition late_odd x :=
   (x mod size 72=?1745151667409802762299) &&
   negb (x mod size 74=?11189884633149093189691).

Definition test x (q:nat) :=
   if Nat.eqb q 8 then gate x else
   if Nat.eqb q 9 then (x mod 2048=?1102) || (x mod 2048=?1614) || (x mod 1024=?571) else
   if Nat.eqb q 10 then (x mod 8192=?78) || (x mod 8192=?6222) else
   if Nat.eqb q 11 then (x mod 32768=?10318) || (x mod 32768=?18510) else
   if Nat.eqb q 12 then (x mod 131072=?26702) || (x mod 131072=?59470) else
   if Nat.eqb q 13 then (x mod 262144=?125006) else
   if Nat.eqb q 70 then late_even x else if Nat.eqb q 72 then late_odd x else false.
Definition charge x q := if test x q then 2%nat else 0%nat.

Lemma low x : gate x=true <->
   x mod 512=187 \/ x mod 512=206 \/ x mod 512=315 \/ x mod 512=334.
Proof.
  unfold gate. rewrite andb_true_iff,!orb_true_iff,!Z.eqb_eq.
  pose proof (Z.mod_pos_bound x 128 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/128) 4 ltac:(lia)).
  change 512 with (128*4). rewrite (Z.rem_mul_r x 128 4) by lia. lia.
Qed.
Lemma pos r : 0<size r.
Proof. unfold size. apply Z.pow_pos_nonneg;lia. Qed.
Lemma check70 x : late_even x=true <->
  x mod size 76=26589047229808068520014 \/
  x mod size 76=45478513161286649374798 \/
  x mod size 76=64367979092765230229582.
Proof.
  unfold late_even. rewrite andb_true_iff,negb_true_iff,Z.eqb_eq,Z.eqb_neq.
  change (size 76) with (size 74*4).
  rewrite Z.rem_mul_r by (pose proof (pos 74);lia).
  change (size 74) with 18889465931478580854784.
  pose proof (Z.mod_pos_bound x 18889465931478580854784 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/18889465931478580854784) 4 ltac:(lia)). lia.
Qed.
Lemma check72 x : late_odd x=true <->
  x mod size 74=1745151667409802762299 \/
  x mod size 74=6467518150279447975995 \/
  x mod size 74=15912251116018738403387.
Proof.
  unfold late_odd. rewrite andb_true_iff,negb_true_iff,Z.eqb_eq,Z.eqb_neq.
  change (size 74) with (size 72*4).
  rewrite Z.rem_mul_r by (pose proof (pos 72);lia).
  change (size 72) with 4722366482869645213696.
  pose proof (Z.mod_pos_bound x 4722366482869645213696 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/4722366482869645213696) 4 ltac:(lia)). lia.
Qed.

Local Ltac read_line :=
  unfold test; cbn [Nat.eqb]; unfold marked,book;
  cbn [existsb whenAt fst snd Nat.eqb andb orb];
  apply eq_true_iff_eq; unfold hits,width,tail; cbn [fst snd];
  rewrite !orb_true_iff,!Z.eqb_eq.

Lemma same x q : test x q=marked x q.
Proof.
  destruct (Nat.eq_dec q 8) as [->|N8].
  { read_line. rewrite low. change (size 9) with 512. intuition discriminate. }
  destruct (Nat.eq_dec q 9) as [->|N9].
  { read_line. change (size 11) with 2048. change (size 10) with 1024. intuition discriminate. }
  destruct (Nat.eq_dec q 10) as [->|N10].
  { read_line. change (size 13) with 8192. intuition discriminate. }
  destruct (Nat.eq_dec q 11) as [->|N11].
  { read_line. change (size 15) with 32768. intuition discriminate. }
  destruct (Nat.eq_dec q 12) as [->|N12].
  { read_line. change (size 17) with 131072. intuition discriminate. }
  destruct (Nat.eq_dec q 13) as [->|N13].
  { read_line. change (size 18) with 262144. intuition discriminate. }
  destruct (Nat.eq_dec q 70) as [->|N70].
  { read_line. rewrite check70.  intuition discriminate. }
  destruct (Nat.eq_dec q 72) as [->|N72].
  { read_line. rewrite check72.  intuition discriminate. }
  unfold test,marked,book. cbn [existsb]. unfold whenAt. cbn [fst snd].
  rewrite (proj2 (Nat.eqb_neq _ _) N8), (proj2 (Nat.eqb_neq _ _) (not_eq_sym N8)).
  rewrite (proj2 (Nat.eqb_neq _ _) N9), (proj2 (Nat.eqb_neq _ _) (not_eq_sym N9)).
  rewrite (proj2 (Nat.eqb_neq _ _) N10), (proj2 (Nat.eqb_neq _ _) (not_eq_sym N10)).
  rewrite (proj2 (Nat.eqb_neq _ _) N11), (proj2 (Nat.eqb_neq _ _) (not_eq_sym N11)).
  rewrite (proj2 (Nat.eqb_neq _ _) N12), (proj2 (Nat.eqb_neq _ _) (not_eq_sym N12)).
  rewrite (proj2 (Nat.eqb_neq _ _) N13), (proj2 (Nat.eqb_neq _ _) (not_eq_sym N13)).
  rewrite (proj2 (Nat.eqb_neq _ _) N70), (proj2 (Nat.eqb_neq _ _) (not_eq_sym N70)).
  rewrite (proj2 (Nat.eqb_neq _ _) N72), (proj2 (Nat.eqb_neq _ _) (not_eq_sym N72)).
  reflexivity.
Qed.

Lemma mirror x y : (x+y) mod 512=137 ->
   (charge x 8<>charge y 8 <-> x mod 256=187 \/ x mod 256=206).
Proof.
  intro S. rewrite Z.add_mod in S by lia.
  pose proof (Z.mod_pos_bound x 512 ltac:(lia)).
  pose proof (Z.mod_pos_bound y 512 ltac:(lia)).
  pose proof (Z.div_mod (x mod 512 + y mod 512) 512 ltac:(lia)) as T.
  rewrite S in T.
  assert (A:x mod 512=x mod 256 \/ x mod 512=x mod 256+256).
  { pose proof (Z.rem_mul_r x 256 2 ltac:(lia) ltac:(lia)) as D.
    change (256*2) with 512 in D. pose proof (Z.mod_pos_bound (x/256) 2 ltac:(lia)). lia. }
  change ((if gate x then 2%nat else 0%nat)<>(if gate y then 2%nat else 0%nat) <-> x mod 256=187 \/ x mod 256=206).
  pose proof (low x) as L. pose proof (low y) as R.
  pose proof (Z.mod_pos_bound x 256 ltac:(lia)).
  destruct (gate x),(gate y);lia.
Qed.
Definition pair x y := (x+y) mod 512=137.
Definition split x y := charge x 8<>charge y 8.

Definition whole p := forall k l:nat,
    Z.of_nat k mod size p=Z.of_nat l mod size p ->
    forall q,(8<=q)%nat -> charge (Z.of_nat k) q=charge (Z.of_nat l) q.
Definition single p := forall k l:nat,
    Z.of_nat k mod size p=Z.of_nat l mod size p ->
    charge (Z.of_nat k) 8=charge (Z.of_nat l) 8.
Definition twins p := forall k l u v:nat,
    pair (Z.of_nat k) (Z.of_nat l) -> pair (Z.of_nat u) (Z.of_nat v) ->
    Z.of_nat k mod size p=Z.of_nat u mod size p ->
    (split (Z.of_nat k) (Z.of_nat l) <-> split (Z.of_nat u) (Z.of_nat v)).

Theorem whole_price p : whole p <-> (76<=p)%nat.
Proof.
  split.
  - intro H. destruct (le_dec 76 p) as [L|L];[easy|exfalso].
    set (x:=7699581298329487665230). set (y:=x+size 75).
    assert (T:forall z,0<=z->Z.of_nat (Z.to_nat z)=z) by (intros;now apply Z2Nat.id).
    specialize (H (Z.to_nat x) (Z.to_nat y)).
    rewrite (T x),(T y) in H by (unfold y,x;pose proof (pos 75);lia).
    assert (E:x mod size p=y mod size p) by (apply (less _ _ _ 75);[lia|vm_compute;reflexivity]).
    specialize (H E 70%nat ltac:(lia)). vm_compute in H;discriminate.
  - intros L k l E q Q. unfold charge. rewrite !same.
    exact (determine _ _ (less _ _ _ _ L E) q).
Qed.

Theorem single_price p : single p <-> (9<=p)%nat.
Proof.
  split.
  - intro H. destruct (le_dec 9 p) as [L|L];[easy|exfalso].
    assert (E:187 mod size p=443 mod size p) by (apply (less _ _ _ 8);[lia|vm_compute;reflexivity]).
    specialize (H 187%nat 443%nat E). vm_compute in H. discriminate.
  - intros L k l E.
    assert (J:Z.of_nat k mod 512=Z.of_nat l mod 512) by exact (less _ _ _ _ L E).
    assert (R:gate (Z.of_nat k)=gate (Z.of_nat l)).
    { apply eq_true_iff_eq. now rewrite !low,J. }
    change ((if gate (Z.of_nat k) then 2%nat else 0%nat)=
            (if gate (Z.of_nat l) then 2%nat else 0%nat)).
    now rewrite R.
Qed.

Theorem twins_price p : twins p <-> (8<=p)%nat.
Proof.
  split.
  - intro H. destruct (le_dec 8 p) as [L|L];[easy|exfalso].
    assert (E:59 mod size p=187 mod size p) by (apply (less _ _ _ 7);[lia|vm_compute;reflexivity]).
    specialize (H 59%nat 78%nat 187%nat 462%nat eq_refl eq_refl E).
    assert (V:split 187 462) by (vm_compute;discriminate).
    pose proof (proj2 H V) as P. apply P;vm_compute;reflexivity.
  - intros L k l u v S T E. unfold split.
    assert (J:Z.of_nat k mod 256=Z.of_nat u mod 256) by exact (less _ _ _ _ L E).
    rewrite (mirror _ _ S),(mirror _ _ T),J. easy.
Qed.


(* One question can be strictly cheaper than deciding the event.
   After 18 digits any two real losses must name the same depth. *)
Definition truncated a b := Nat.min 18 (Nat.min (width a) (width b)).
Definition isolated a b :=
   Nat.eqb (whenAt a) (whenAt b) ||
   negb (tail a mod size (truncated a b) =? tail b mod size (truncated a b)).
Lemma locations : forallb (fun a=>forallb (isolated a) book) book=true.
Proof. vm_compute;reflexivity. Qed.

Lemma one_depth x y q r : marked x q=true -> marked y r=true ->
  x mod size 18=y mod size 18 -> q=r.
Proof.
  unfold marked. rewrite !existsb_exists. intros [a [A X]] [b [B Y]] M.
  unfold hits in X,Y. rewrite andb_true_iff,Nat.eqb_eq,Z.eqb_eq in X,Y.
  destruct X as [<- D],Y as [<- E].
  pose proof locations as P. rewrite forallb_forall in P. specialize (P a A).
  rewrite forallb_forall in P. specialize (P b B).
  unfold isolated in P. rewrite orb_true_iff,Nat.eqb_eq,negb_true_iff,Z.eqb_neq in P.
  destruct P as [T|T];[easy|exfalso;apply T].
  unfold truncated. rewrite <-D,<-E,!Z.mod_mod_divide by (apply small;lia).
  apply (less _ _ _ 18);[lia|exact M].
Qed.

Definition separate p := forall k l q r:nat,
    Z.of_nat k mod size p=Z.of_nat l mod size p ->
    (8<=q)%nat -> (8<=r)%nat ->
    charge (Z.of_nat k) q=2%nat -> charge (Z.of_nat l) r=2%nat -> q=r.
Theorem depth_price p : separate p <-> (18<=p)%nat.
Proof.
  split.
  - intro H. destruct (le_dec 18 p) as [L|L];[easy|exfalso].
    set (x:=125006). set (y:=26589047229808068520014).
    specialize (H (Z.to_nat x) (Z.to_nat y) 13%nat 70%nat).
    rewrite !Z2Nat.id in H by (unfold x,y;lia).
    assert (E:x mod size p=y mod size p) by (apply (less _ _ _ 17);[lia|vm_compute;reflexivity]).
    specialize (H E ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
    discriminate.
  - intros L k l q r M A B. unfold charge. rewrite !same.
    destruct (marked (Z.of_nat k) q) eqn:T,(marked (Z.of_nat l) r) eqn:U;try discriminate.
    intros. apply (one_depth _ _ _ _ T U); now apply (less _ _ _ _ L).
Qed.
Theorem at_most_one x q r : charge x q=2%nat -> charge x r=2%nat -> q=r.
Proof.
  unfold charge. rewrite !same. destruct (marked x q) eqn:A,(marked x r) eqn:B;
    try discriminate. intros. exact (one_depth _ _ _ _ A B eq_refl).
Qed.
