(* Pair consecutive coefficients, without assuming the count is a power of two. *)
From Stdlib Require Import Reals Psatz ZArith PeanoNat Arith List.
Require Import OddArithmetic InverseOdd OddProducts.
Require FlatRoster.
Module F := FlatRoster.
Open Scope nat_scope.

Fixpoint ways (n k:nat) :=
 match k with O=>1 | S j=>ways n j + F.bin n (S j) end.
Definition hit n k := k<n /\ exists b,ways n k=power b.
Fixpoint common (k:nat) := match k with O=>1 | S j=>Nat.lcm (common j) (S j) end.

Lemma pair_step n i : ways n (i+2)=ways n i+F.bin (S n) (i+2).
Proof.
  replace (i+2) with (S (S i)) by lia. cbn [ways]. rewrite (F.next n (S i)). lia.
Qed.
Lemma legal n k : ways (S n) (S k)=ways n k+ways n (S k).
Proof.
  induction k;cbn [ways] in *.
  - rewrite F.next,!F.left;lia.
  - rewrite (F.next n (S k)); lia.
Qed.
Lemma all n : ways n n=power n.
Proof.
  induction n;[reflexivity|]. rewrite legal,du. replace (ways n (S n)) with (ways n n).
  - lia.
  - cbn [ways]. rewrite F.out by lia. lia.
Qed.
Lemma middle t : S t=ways (S t) 1 - 1.
Proof.
  pose proof (F.count t 0) as eq. rewrite F.left in eq.
  cbn [ways];lia.
Qed.
Lemma complement n i j : n=i+j+1 -> ways n i+ways n j=power n.
Proof.
  revert i j. induction n;[intros;lia|].
  intros [|i] [|j] len_.
  - replace n with 0 by lia. reflexivity.
  - assert (n=S j) by lia. subst n.
    pose proof (all (S (S j))) as eq.
    change (ways (S (S j)) (S j)+F.bin (S (S j)) (S (S j))=power (S (S j))) in eq.
    rewrite F.edge in eq. cbn [ways] in *;lia.
  - assert (n=S i) by lia. subst n.
    pose proof (all (S (S i))) as eq.
    change (ways (S (S i)) (S i)+F.bin (S (S i)) (S (S i))=power (S (S i))) in eq.
    rewrite F.edge in eq. cbn [ways] in *;lia.
  - rewrite !legal,du. pose proof (IHn i (S j) ltac:(lia)).
    pose proof (IHn (S i) j ltac:(lia)). lia.
Qed.
Lemma halfway k : hit (2*k+1) k.
Proof.
  split;[lia|]. exists (2*k).
  pose proof (complement (2*k+1) k k ltac:(lia)).
  rewrite pp in H. change (ways (2*k+1) k+ways (2*k+1) k=power (2*k)*2) in H. lia.
Qed.
Lemma all_divide k i : 0<i<=k -> Nat.divide i (common k).
Proof.
  induction k;intro l;[lia|].
  cbn [common]. destruct (Nat.eq_dec i (S k));[subst;apply Nat.divide_lcm_r|].
  eapply Nat.divide_trans; [apply IHk;lia|apply Nat.divide_lcm_l].
Qed.
Lemma least k m : (forall i,0<i<=k->Nat.divide i m) -> Nat.divide (common k) m.
Proof.
  induction k;intro ok; [apply Nat.divide_1_l|].
  apply Nat.lcm_least;[apply IHk;intros;apply ok;lia|apply ok;lia].
Qed.

Lemma clear n m c : (forall i,0<i<=2*m+1->Nat.divide i c) ->
 Nat.divide (S n) (c*ways n (2*m+1)).
Proof.
  induction m;intro enough.
  - replace (ways n (2*0+1)) with (S n).
    + apply Nat.divide_factor_r.
    + destruct n; [reflexivity|]. change (S (S n)=ways (S n) 1). pose proof (middle n). cbn [ways] in *. lia.
  - replace (2*S m+1) with (2*m+1+2) by lia. rewrite pair_step,Nat.mul_add_distr_l.
    apply Nat.divide_add_r;[apply IHm;intros;apply enough;lia|].
    destruct (enough (2*m+1+2) ltac:(lia)) as [q e].
    replace (2*m+1+2) with (S (2*m+2)) in * by lia. exists (q*F.bin n (2*m+2)).
    rewrite e,<-Nat.mul_assoc,F.count;ring.
Qed.

Open Scope R_scope.
Lemma run_next n i :
 (INR (F.bin n i)) * (1-INR (S n)/INR (S i)) = - INR (F.bin n (S i)).
Proof.
  pose proof (F.count n i) as c. rewrite F.next in c.
  apply (f_equal INR) in c. rewrite !mult_INR,plus_INR in c.
  apply Rmult_eq_reg_l with (INR (S i)); [|apply not_0_INR;lia].
  replace (INR (S i)*(INR (F.bin n i)*(1-INR (S n)/INR (S i))))
    with ((INR (S i)-INR (S n))*INR (F.bin n i)) by (field;apply not_0_INR;lia).
  nra.
Qed.
Lemma paired n i : run (S n) 0 (2*i)=INR (F.bin n (2*i)).
Proof.
  induction i.
  - change (1=INR (F.bin n 0)). now rewrite F.left.
  - replace (2*S i)%nat with (S (S (2*i))) by lia.
    cbn [run]. rewrite !Nat.add_0_l,IHi,run_next. rewrite <-Ropp_mult_distr_l,run_next. ring.
Qed.
Lemma odd_term n i :
 INR (F.bin (S n) (S (2*i))) = INR (S n)*(reci i*run (S n) 0 (2*i)).
Proof.
  pose proof (F.count n (2*i)) as c. apply (f_equal INR) in c. rewrite !mult_INR in c.
  replace (INR (S (2*i))) with (ODD i) in c by
    (unfold ODD;rewrite S_INR,mult_INR;reflexivity).
  rewrite paired. apply Rmult_eq_reg_l with (ODD i);[|apply nz].
  rewrite c. unfold reci. field;apply nz.
Qed.
Lemma meter_eq n m :
 INR (ways n (2*m+1))=INR (S n)*meter (S n) (S m).
Proof.
  induction m.
  - change (INR (1+F.bin n 1)=INR (S n)*(0+reci 0*run (S n) 0 0)).
    pose proof (odd_term n 0) as q. replace (2*0)%nat with O in q by reflexivity. rewrite (F.next n 0),F.left in q.
    rewrite Rplus_0_l. exact q.
  - replace (2*S m+1)%nat with (2*m+1+2)%nat by lia.
    rewrite pair_step,plus_INR,IHm.
    replace (2*m+1+2)%nat with (S (2*(S m))) by lia. rewrite odd_term.
    unfold meter. rewrite <-Rmult_plus_distr_l. reflexivity.
Qed.


Open Scope nat_scope.

Lemma one_count n : F.bin n 1=n.
Proof.
  destruct n; [reflexivity|]. pose proof (F.count n 0) as e. rewrite F.left in e. nia.
Qed.
Lemma two_count n : 2*F.bin n 2+n=n*n.
Proof.
  pose proof (F.count n 1) as e. rewrite F.next,one_count in e. nia.
Qed.
Lemma larger n i k : i<=k -> ways n i <= ways n k.
Proof.
  intro h. induction h; [lia|].
  change (ways n i<=ways n m+F.bin n (S m)). lia.
Qed.

Lemma lower_count n k h : 3<=k -> 8*h<=S n -> 0<h ->
 S n*h*h<ways n k.
Proof.
  intros low big high. pose proof (two_count n) as eq.
  assert (enough: 3*h*h < F.bin n 2).
  { pose proof (Nat.mul_le_mono (4*h) n (3*h) (n-1) ltac:(lia) ltac:(lia)).
    nia. }
  pose proof (F.count n 2) as total.
  pose proof (larger n 3 k low) as li.
  replace 3 with (1+2) in li at 1 by lia. rewrite pair_step in li.
  assert (trip:S n*(3*h*h)<S n*F.bin n 2) by (apply Nat.mul_lt_mono_pos_l;lia).
  replace (S n*(3*h*h)) with (3*(S n*h*h)) in trip by ring.
  rewrite <-total in trip. change (3*(S n*h*h)<3*F.bin (S n) 3) in trip.
  change (ways n 1+F.bin (S n) 3<=ways n k) in li. lia.
Qed.

Lemma high_excluded n m u t r v :
 S n=power u*(2*r+1) -> S m=power t*(2*v+1) -> 0<m ->
 2*m+1<power u -> t+3<=u -> ~hit n (2*m+1).
Proof.
  intros row half_ posM narrow high [_ [b eq]].
  assert (div:Nat.divide (power u) (S n)).
  { exists (2*r+1). nia. }
  destruct (normal_meter (S n) u t v div high ltac:(lia)) as [z [odd form]].
  assert (powerEq: (U b=U (u+(t+t))*(INR (2*r+1)*z))%R).
  { unfold U at 1.
    rewrite <-eq,meter_eq,half_,form,row,mult_INR.
    rewrite times,(times t t). unfold U. ring. }
  assert (oddFactor:one (INR (2*r+1))).
  { exists (INR r). split;[apply nat_in|]. rewrite plus_INR,mult_INR. cbn. ring. }
  pose proof (double_power _ _ _ (prod_one _ _ oddFactor odd) powerEq) as limit.
  pose proof (mono _ _ limit) as up. rewrite pp,(pp t t) in up.
  assert (space:power u<=S n) by (apply Nat.divide_pos_le;[lia|assumption]).
  pose proof (mono _ _ high). rewrite pp in H.
  change (power t*8<=power u) in H.
  pose proof (lower_count n (2*m+1) (power t) ltac:(lia) ltac:(lia) (p_pos t)) as too.
  rewrite eq in too. nia.
Qed.

Require DeeperRows.
Module D := DeeperRows.

Lemma odd_coprime n r : Nat.gcd (2*r+1) (power n)=1.
Proof.
  pose proof (Nat.gcd_divide_l (2*r+1) (power n)) as l.
  pose proof (Nat.gcd_divide_r (2*r+1) (power n)) as g.
  set (a:=Nat.gcd (2*r+1) (power n)) in *.
  destruct (Nat.eq_dec a 0) as [e|ne].
  - rewrite e in l. apply Nat.divide_0_l in l. lia.
  - destruct (Nat.eq_dec a 1);[assumption|].
    destruct (D.prime_factor a ltac:(lia)) as [p [pr dv]].
    assert (p2:p=2).
    { destruct (proj2 D.prime2 p (D.primePower p 2 n pr (Nat.divide_trans _ _ _ dv g)));
        [destruct pr;lia|assumption]. }
    subst p. destruct (Nat.divide_trans _ _ _ dv l). lia.
Qed.
Lemma together d e a : Nat.gcd d e=1 -> Nat.divide d a -> Nat.divide e a -> Nat.divide (d*e) a.
Proof.
  intros cop [b eq] hit. rewrite eq in hit. rewrite Nat.gcd_comm in cop.
  destruct (Nat.gauss e d b ltac:(rewrite Nat.mul_comm; exact hit) cop) as [k val].
  exists k. rewrite eq,val. ring.
Qed.
Lemma odd_cover n t : n<power (S t) ->
 exists r,Nat.divide (common n) (power t*(2*r+1)).
Proof.
  intro low. induction n as [|n ih].
  - exists 0. apply Nat.divide_1_l.
  - destruct (ih ltac:(lia)) as [a ab].
    destruct (twos (S n) ltac:(lia)) as [u [b form]].
    assert (lim:u<=t).
    { destruct (Nat.le_gt_cases u t); [assumption|].
      pose proof (mono (S t) u ltac:(lia)). nia. }
    exists (2*a*b+a+b).
    replace (2*(2*a*b+a+b)+1) with ((2*a+1)*(2*b+1)) by ring.
    apply Nat.lcm_least.
    + rewrite Nat.mul_assoc. now apply Nat.divide_mul_l.
    + replace (power t*((2*a+1)*(2*b+1))) with (power t*(2*b+1)*(2*a+1)) by ring.
      apply Nat.divide_mul_l. rewrite form.
      apply Nat.mul_divide_mono_r. now apply big_dvd.
Qed.


Definition covers k c := forall n, hit n k -> Nat.divide (S n) (common k*c).
Definition exception k := exists d,S k=power d.

Lemma need_four k c : 0<k -> covers k c -> exception k -> Nat.divide 4 c.
Proof.
  intros nonempty ok [[|t] eq].
  - unfold power in eq. cbn in eq.
    lia.
  - specialize (ok _ (halfway k)). rewrite du in eq.
    replace (S (2*k+1)) with (power t*4) in ok by lia.
    destruct (odd_cover k t ltac:(rewrite du;lia)) as [r clear].
    pose proof (Nat.divide_trans _ _ _ ok (Nat.mul_divide_mono_r _ _ c clear)) as chain.
    rewrite <-Nat.mul_assoc in chain.
    apply (proj1 (Nat.mul_divide_cancel_l 4 ((2*r+1)*c) (power t)
      ltac:(pose proof (p_pos t);lia))) in chain.
    apply (Nat.gauss 4 (2*r+1) c chain).
    rewrite Nat.gcd_comm. exact (odd_coprime 2 r).
Qed.
Lemma low_power m c u t v : 0<m -> S m=power t*(2*v+1) ->
  (exception (2*m+1) -> Nat.divide 4 c) ->
  (power u<=2*m+1 \/ u<=t+2) ->
  Nat.divide (power u) (common (2*m+1)*c).
Proof.
  intros posM eq power2 lim.
  destruct (Nat.le_gt_cases (power u) (2*m+1)) as [ordinary|large].
  - apply Nat.divide_mul_l. apply all_divide;split;[apply p_pos|assumption].
  - assert (height:u<=t+2) by lia.
    assert (exact_v:v=0).
    { pose proof (mono _ _ height) as size. rewrite pp in size.
      change (power u<=power t*4) in size.
      destruct v; [reflexivity|]. pose proof (p_pos t).
      assert (3<=2*S v+1) by lia. pose proof (Nat.mul_le_mono_l _ _ (power t) H0). lia. }
    subst v. rewrite Nat.mul_1_r in eq.
    assert (special:exception (2*m+1)) by (exists (S t);rewrite du;lia).
    specialize (power2 special).
    apply Nat.divide_trans with (power (t+2)); [apply big_dvd;assumption|].
    rewrite pp. change (Nat.divide (power t*4) (common (2*m+1)*c)).
    apply Nat.divide_trans with (common (2*m+1)*4).
    + apply Nat.mul_divide_mono_r. apply all_divide;lia.
    + now apply Nat.mul_divide_mono_l.
Qed.

Lemma limit m c : 0<m -> (exception (2*m+1) -> Nat.divide 4 c) -> covers (2*m+1) c.
Proof.
  intros low need n paid.
  destruct (twos (S n) ltac:(lia)) as [u [r row]].
  destruct (twos (S m) ltac:(lia)) as [t [v half_]].
  assert (cap:power u<=2*m+1 \/ u<=t+2).
  { destruct (Nat.le_gt_cases (power u) (2*m+1));[tauto|].
    destruct (Nat.le_gt_cases u (t+2));[tauto|].
    exfalso. exact (high_excluded n m u t r v row half_ low ltac:(lia) ltac:(lia) paid). }
  rewrite row,Nat.mul_comm. apply together; [apply odd_coprime| |now apply (low_power m c u t v)].
  apply Nat.divide_mul_l.
  destruct paid as [more [b price]].
  pose proof (clear n m (common (2*m+1)) ltac:(intros;apply all_divide;assumption)) as D.
  rewrite price,Nat.mul_comm in D.
  apply (Nat.gauss _ (power b)); [|apply odd_coprime].
  apply Nat.divide_trans with (S n); [rewrite row;apply Nat.divide_factor_r|exact D].
Qed.
