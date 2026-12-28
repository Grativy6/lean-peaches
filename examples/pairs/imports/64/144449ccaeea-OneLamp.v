(* A comparator of a single residue still recovers the whole clock.
   More generally it suffices for one pair across the high bit to differ. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia Bool.
Require Import PublicCounter ShiftedRow BinaryRows.

Definition Lamp := nat -> bool.
Definition sensitive (f:Lamp) b := exists x,x<pow b /\ f x<>f (x+pow b).
Definition signal (f:Lamp) k b n := f (count n k mod pow b).
Definition period (g:Lamp) q := forall n,g (n+q)=g n.
Definition same (g:Lamp) u v := forall t,g (u+t)=g (v+t).
Definition prefix (g:Lamp) t u v := forall i,i<t -> g (u+i)=g (v+i).
Definition faithful (g:Lamp) q := forall u v,same g u v <-> u mod q=v mod q.
Definition recovers (g:Lamp) q t := forall u v,prefix g t u v <-> u mod q=v mod q.
Definition zeroLamp : Lamp := fun y=>Nat.eqb y 0.

Lemma prior k n a b (H:(unit b|row n (S k)-Z.of_nat a)%Z) :
  count n k mod pow b=a mod pow b.
Proof.
  destruct H as [q Q]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod.
  rewrite read_row in Q. unfold count. unfold unit in Q.
  replace (Z.of_nat (RowScale.ways n k)) with (Z.of_nat a+q*Z.of_nat (pow b))%Z by lia.
  apply Z_mod_plus_full.
Qed.
Lemma cycle (f:Lamp) k b (P:0<k) : period (signal f k b) (span_at k b).
Proof.
  intros n. unfold signal. f_equal. apply prior. unfold count. rewrite <-read_row.
  exact (period_row _ _ _ P).
Qed.
Lemma detects k b (f:Lamp) (P:0<k) (S0:sensitive f b) u :
  exists n,u<=n /\ signal f k (S b) (n+span_at k b)<>signal f k (S b) n.
Proof.
  destruct S0 as (a&A&N).
  destruct (available _ _ u (S b) (Z.of_nat a) (top k P)) as (n&L&M&H).
  exists n. split;[lia|].
  destruct (moving _ _ b n (top k P) M) as [c C].
  assert (V:(unit (S b)|row (n+span_at k b)%nat (S k)-Z.of_nat (a+pow b))%Z).
  { destruct H as [q Q]. rewrite unit_step in Q |- *. exists (q+c)%Z.
    rewrite Nat2Z.inj_add. change (Z.of_nat (pow b)) with (unit b).
    unfold span_at. nia. }
  unfold signal. rewrite (prior _ _ _ _ V),(prior _ _ _ _ H).
  rewrite (Nat.mod_small a),(Nat.mod_small (a+pow b))
    by (unfold pow in *;rewrite Nat.pow_succ_r';lia).
  intro E. apply N. now symmetry.
Qed.

Lemma normal (g:Lamp) q (G:period g q) n : g (n mod q)=g n.
Proof.
  destruct (Nat.eq_dec q 0) as [->|P];[reflexivity|].
  assert (I:forall a v,g a=g (a+v*q)).
  { intros a v. induction v;[now rewrite Nat.mul_0_l,Nat.add_0_r|].
    rewrite Nat.mul_succ_l,Nat.add_assoc,G. exact IHv. }
  transitivity (g (n mod q + (n/q)*q));[apply I|]. f_equal.
  pose proof (Nat.div_mod n q P). nia.
Qed.
Lemma forward g q (G:period g q) u v : u mod q=v mod q -> same g u v.
Proof.
  intros E i. rewrite <- (normal g q G (u+i)),<- (normal g q G (v+i)).
  rewrite (Nat.Div0.add_mod u i q),(Nat.Div0.add_mod v i q),E. reflexivity.
Qed.

(* Specialize the undo-a-doubling idea of PublicCounter to any binary signal.
   The half-period only needs one separating position past each start. *)
Lemma split_half y q (P:0<q) : (y+y) mod (q+q)=0 ->
  y mod (q+q)=0 \/ y mod (q+q)=q.
Proof.
  rewrite Nat.Div0.add_mod. pose proof (Nat.mod_upper_bound y (q+q) ltac:(lia)).
  set (r:=y mod (q+q)) in *. destruct (lt_dec r q).
  - rewrite Nat.mod_small by lia. lia.
  - replace ((r+r) mod (q+q)) with (r+r-(q+q)) by (apply (Nat.mod_unique _ _ 1);lia). lia.
Qed.
Definition repeats (g:Lamp) u d := forall n,u<=n -> g (n+d)=g n.
Theorem precise (g:Lamp) j (G:period g (pow (S j)))
    (D:forall u,exists n,u<=n /\ g (n+pow j)<>g n) :
    faithful g (pow (S j)).
Proof.
  assert (strip:forall i u d,repeats g u d ->
    (pow i*d) mod pow (S j)=0 -> d mod pow (S j)=0).
  { induction i as [|i ih]; intros u d H E.
    - change ((1*d) mod pow (S j)=0) in E. now rewrite Nat.mul_1_l in E.
    - assert (R:repeats g u (d+d)).
      { intros n L. rewrite Nat.add_assoc,H,H;auto;lia. }
      change ((2*pow i*d) mod pow (S j)=0) in E.
      replace (2*pow i*d) with (pow i*(d+d)) in E by ring.
      specialize (ih u _ R E). assert (J:pow (S j)=pow j+pow j) by
        (unfold pow;rewrite Nat.pow_succ_r';lia).
      rewrite J in ih. destruct (split_half _ _ (power j) ih) as [W|W];[now rewrite J|].
      exfalso. destruct (D u) as (n&L&A). apply A.
      replace (g n) with (g (n+d)) by now apply H.
      rewrite <- (normal _ _ G (n+pow j)),<- (normal _ _ G (n+d)). f_equal.
      rewrite J,(Nat.Div0.add_mod n d),W,(Nat.Div0.add_mod n (pow j)).
      rewrite (Nat.mod_small (pow j) (pow j+pow j)) by (pose proof (power j);lia).
      reflexivity. }
  assert (split:forall u v,u<=v -> same g u v -> u mod pow (S j)=v mod pow (S j)).
  { intros u v L T.
    assert (R:repeats g u (v-u)).
    { intros n A. specialize (T (n-u)).
      replace (u+(n-u)) with n in T by lia. replace (n+(v-u)) with (v+(n-u)) by lia. now symmetry. }
    pose proof (strip (S j) u _ R ltac:(rewrite Nat.mul_comm;apply Nat.Div0.mod_mul)) as W.
    replace v with (u+(v-u)) at 1 by lia.
    now rewrite (Nat.Div0.add_mod u (v-u)),W,Nat.add_0_r,Nat.Div0.mod_mod. }
  intros u v. split;[|apply forward;exact G]. intro T.
  destruct (Nat.le_ge_cases u v);[now apply split|symmetry;apply split;[lia|intro t;symmetry;apply T]].
Qed.

Lemma option_test (f:Lamp) b :
   sensitive f b \/ (forall x,x<pow b -> f x=f (x+pow b)).
Proof.
  assert (T:forall w,w<=pow b -> sensitive f b \/ (forall x,x<w->f x=f (x+pow b))).
  { induction w as [|w ih];intro L;[right;intros;lia|].
    destruct (ih ltac:(lia)) as [I|I];[now left|].
    destruct (Bool.bool_dec (f w) (f (w+pow b))) as [E|E].
    - right. intros x H. destruct (Nat.eq_dec x w);[now subst|apply I;lia].
    - left. exists w. split;[lia|exact E]. }
  apply T. lia.
Qed.
Lemma drop_bit (f:Lamp) b (F:forall x,x<pow b -> f x=f (x+pow b)) y :
   f (y mod pow (S b))=f (y mod pow b).
Proof.
  replace (pow (S b)) with (2^b*2) by (unfold pow;rewrite Nat.pow_succ_r';lia).
  unfold pow. rewrite Nat.Div0.mod_mul_r.
  pose proof (Nat.mod_upper_bound (y/2^b) 2 ltac:(lia)).
  destruct (Nat.eq_dec ((y/2^b) mod 2) 0).
  - now rewrite e,Nat.mul_0_r,Nat.add_0_r.
  - replace ((y/2^b) mod 2) with 1 by lia. rewrite Nat.mul_1_r.
    symmetry. apply F,Nat.mod_upper_bound. pose proof (power b);lia.
Qed.

Theorem test_iff k b f (P:0<k) :
   faithful (signal f k (S b)) (span_at k (S b)) <-> sensitive f b.
Proof.
  split.
  - intro H. destruct (option_test f b) as [Y|N];[assumption|exfalso].
    assert (E:same (signal f k (S b)) 0 (span_at k b)).
    { intro i. unfold signal. rewrite !(drop_bit f b N),Nat.add_0_l,Nat.add_comm.
      symmetry. exact (cycle f k b P i). }
    apply H in E. unfold span_at in E. rewrite more in E.
    pose proof (power (Nat.log2 k+b)). rewrite !Nat.mod_small in E by lia. lia.
  - intro A. unfold span_at. rewrite Nat.add_succ_r. apply precise.
    + pose proof (cycle f k (S b) P) as G. unfold span_at in G. now rewrite Nat.add_succ_r in G.
    + exact (detects k b f P A).
Qed.
Lemma zero_on b : sensitive zeroLamp b.
Proof.
  exists 0. split;[apply power|]. unfold zeroLamp. rewrite Nat.add_0_l.
  rewrite (proj2 (Nat.eqb_neq (pow b) 0)) by (pose proof (power b);lia). discriminate.
Qed.

Fixpoint lit (g:Lamp) u t :=
  match t with
  | O=>0
  | S j=>lit g u j + (if g (u+j) then 1 else 0)
  end.
Lemma rotate g u t :
  lit g (S u) t+(if g u then 1 else 0)=lit g u t+(if g (u+t) then 1 else 0).
Proof.
  induction t;cbn [lit];[now rewrite Nat.add_0_r|].
  replace (S u+t) with (u+S t) by lia. lia.
Qed.
Lemma equal_lit g q (G:period g q) u : lit g u q=lit g 0 q.
Proof.
  induction u;[reflexivity|]. pose proof (rotate g u q) as R. rewrite G in R. lia.
Qed.
Lemma counted g t u v (H:prefix g t u v) : lit g u t=lit g v t.
Proof.
  induction t;[reflexivity|]. cbn [lit]. rewrite H by lia.
  rewrite IHt;[reflexivity|intros i I;apply H;lia].
Qed.

Lemma missing_last g q (G:period g (S q)) u v
  (H:prefix g q u v) : same g u v.
Proof.
  pose proof (equal_lit g (S q) G u) as U.
  pose proof (equal_lit g (S q) G v) as V.
  pose proof (counted g _ _ _ H) as C.
  assert (L:g (u+q)=g (v+q)).
  { rewrite <- V in U. cbn [lit] in U.
    destruct (g (u+q)),(g (v+q));auto;lia. }
  assert (cycle_back : forall n t,g (n+t)=g (n+(t mod S q))).
  { intros n t. rewrite <- (normal g (S q) G (n+t)),<- (normal g (S q) G (n+t mod S q)).
    f_equal. rewrite (Nat.Div0.add_mod n t),(Nat.Div0.add_mod n (t mod S q)).
    now rewrite Nat.Div0.mod_mod. }
  intro t. rewrite (cycle_back u t),(cycle_back v t).
  pose proof (Nat.mod_upper_bound t (S q) ltac:(lia)).
  destruct (Nat.eq_dec (t mod S q) q) as [->|N];[exact L|apply H;lia].
Qed.

Theorem one_short k b f (P:0<k) :
  recovers (signal f k (S b)) (span_at k (S b)) (span_at k (S b)-1) <-> sensitive f b.
Proof.
  rewrite <- (test_iff k b f P). pose proof (cycle f k (S b) P) as G.
  split.
  - intros V u v. split.
    + intro H. apply V. intros i _;apply H.
    + apply forward;exact G.
  - intros H u v. rewrite <- (H u v). split.
    + pose proof (power (Nat.log2 k+S b)).
      unfold span_at in *. destruct (pow (Nat.log2 k+S b)) as [|q];[lia|].
      replace (S q-1) with q by lia. apply missing_last. exact G.
    + intros E i _. apply E.
Qed.

Theorem sharp b :
  ~recovers (signal zeroLamp 1 (S b)) (span_at 1 (S b)) (span_at 1 (S b)-2).
Proof.
  set (q:=pow (S b)). change (~recovers (signal zeroLamp 1 (S b)) q (q-2)).
  assert (Q:2<=q) by (unfold q,pow;replace 2 with (2^1) at 1 by reflexivity;apply Nat.pow_le_mono_r;lia).
  intro R. assert (V:prefix (signal zeroLamp 1 (S b)) (q-2) 0 1).
  { intros i I. unfold signal,zeroLamp,count.
    assert (E:forall n,RowScale.ways n 1=n+1).
    { intros [|n];[reflexivity|]. pose proof (RowScale.middle n);lia. }
    fold q. rewrite !E,!Nat.mod_small by lia.
    destruct (Nat.eqb_spec (0+i+1) 0),(Nat.eqb_spec (1+i+1) 0);[lia|lia|lia|reflexivity]. }
  apply R in V. rewrite !Nat.mod_small in V by lia. lia.
Qed.
