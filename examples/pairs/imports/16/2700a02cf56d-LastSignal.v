(* Return to the original fixed-width warning. A last hit is not
   merely a bound. Its existence also uses the complementary halfway row. *)
From Stdlib Require Import Arith Lia Classical_Prop.
Require Import TwoPrices ClashAt.
Require RowScale OddArithmetic SevenLamps QuadraticRows.
Open Scope nat_scope.

Definition bell := SevenLamps.widthCost.
Definition last k n := bell n k /\ forall j,bell j k -> j<=n.

Theorem exact_end k : endless k <-> k<=1.
Proof.
  split.
  - intro E. destruct (le_dec 3 k) as [K|K];[contradiction (stop_large k K E)|].
    destruct (Nat.eq_dec k 2) as [->|N];[|lia].
    destruct (E 91) as [n [N A]].
    apply (proj2 (SevenLamps.power_law n 2)) in A.
    apply QuadraticRows.two_iff in A;lia.
  - intros K m. destruct k as [|[|k]];[| |lia].
    + exists (S m). split;[lia|]. split;[lia|].
      exists 0;reflexivity.
    + set (n:=2^(m+2)-1). assert (E:m+2<2^(m+2)) by (apply Nat.pow_gt_lin_r;lia).
      exists n;split;[unfold n;lia|]. split;[unfold n;lia|].
      exists (m+2). change (1+RowScale.F.bin n 1=2^(m+2)).
      rewrite RowScale.one_count. unfold n;lia.
Qed.

Lemma stops k : 2<=k -> exists m,forall n,m<=n -> ~bell n k.
Proof.
  intro K. apply NNPP;intro N.
  assert (E:endless k).
  { intro b. apply NNPP;intro D. apply N. exists b;intros n A B.
    apply D;exists n;split;[assumption|now apply (proj1 (SevenLamps.power_law n k))]. }
  apply exact_end in E;lia.
Qed.
Lemma peak (f:nat->Prop) m : (exists n,n<=m /\ f n) ->
   exists n,n<=m /\ f n /\ forall i,i<=m -> f i -> i<=n.
Proof.
  induction m;intros [n [L P]].
  - exists n;repeat split;auto;lia.
  - destruct (classic (f (S m))) as [Y|N].
    + exists (S m);repeat split;auto.
    + assert (U:n<=m) by (destruct (Nat.eq_dec n (S m));[subst;contradiction|lia]).
      destruct (IHm (ex_intro _ n (conj U P))) as [r [W [R A]]].
      exists r;split;[lia|]. split;[exact R|]. intros i B C.
      apply A;[destruct (Nat.eq_dec i (S m));[subst;contradiction|lia]|assumption].
Qed.
Theorem last_iff k : (exists n,last k n) <-> 2<=k.
Proof.
  split.
  - intros [n [_ G]]. destruct (le_dec k 1) as [K|K];[|lia].
    destruct ((proj2 (exact_end k) K) (S n)) as [x [X H]].
    specialize (G x (proj2 (SevenLamps.power_law x k) H));lia.
  - intro K. destruct (stops k K) as [m M].
    pose proof (proj2 (SevenLamps.power_law _ _) (RowScale.halfway k)) as A.
    assert (P:2*k+1<=m).
    { destruct (le_dec (2*k+1) m) as [L|L];[exact L|exfalso;apply (M (2*k+1));auto;lia]. }
    destruct (peak (fun n=>bell n k) m (ex_intro _ (2*k+1) (conj P A))) as [n [_ [B R]]].
    exists n;split;[assumption|]. intros i H.
    apply R;[|assumption]. destruct (le_dec i m);[assumption|].
    exfalso;apply (M i);auto;lia.
Qed.
Lemma last_two : last 2 90.
Proof.
  split;[now apply QuadraticRows.two_iff;right|].
  intros i A;apply QuadraticRows.two_iff in A;lia.
Qed.

(* A short integer argument for the endpoint at 23. The pair of
   factors has odd parts at most three, and both cannot pay 16. *)
From Stdlib Require Import ZArith.
Require Import PolynomialRows SplitRows HighFactors.
Require OddCarry.
Open Scope Z_scope.
Lemma pays_sixteen x e : 24<x -> (x|3*bits e) -> (16|x).
Proof.
  intros X V. destruct (extract x ltac:(lia)) as [u U].
  assert (D:(2*u+1|bits e*3)).
  { rewrite (Z.mul_comm (bits e) 3). eapply Z.divide_trans;[|exact V].
    exists (bits (depth x));exact U. }
  apply Z.gauss in D;[|rewrite Z.gcd_comm;apply OddCarry.cop;exists u;ring].
  pose proof (Z.divide_pos_le _ 3 ltac:(reflexivity) D) as H.
  destruct (le_dec 4 (depth x)) as [L|L].
  - exact (lower 4 _ _ L (vl x ltac:(lia))).
  - pose proof (bits_mono (depth x) 3 ltac:(lia)).
    change (bits (depth x)<=8) in H0. pose proof (positive (depth x));nia.
Qed.

Lemma cubic n : poly 3 n=(n+1)*(n*n-n+6).
Proof.
  cbn [poly falling]. change (Z.of_nat 0) with 0. change (Z.of_nat 1) with 1.
  change (Z.of_nat 2) with 2. change (Z.of_nat 3) with 3;ring.
Qed.

Open Scope nat_scope.
Lemma last_three : last 3 23.
Proof.
  split.
  - apply (proj2 (SevenLamps.power_law 23 3)). split;[lia|].
    exists 11. apply Nat.eqb_eq. vm_compute;reflexivity.
  - intros n A. destruct (le_dec n 23) as [N|N];auto.
    destruct (proj1 (SevenLamps.power_law n 3) A) as [_ [b B]].
    pose proof (cubic (Z.of_nat n)) as H. rewrite poly_eq,B in H.
    unfold OddArithmetic.power in H. rewrite Nat2Z.inj_pow in H.
    set (x:=Z.of_nat n) in *. change (6*bits b=(x+1)*(x*x-x+6))%Z in H.
    assert (E:(3*bits (S b)=(x+1)*(x*x-x+6))%Z) by (rewrite twice;lia).
    assert (X:(23<x)%Z) by (unfold x;lia).
    destruct (pays_sixteen (x+1) (S b) ltac:(lia) ltac:(rewrite E;apply Z.divide_factor_l)) as [u U].
    destruct (pays_sixteen (x*x-x+6) (S b) ltac:(clear - X;nia) ltac:(rewrite E;apply Z.divide_factor_r)) as [v V].
    assert (P:((x+1)*(x-2)=x*x-x+6-8)%Z) by ring.
    clear - P U V. rewrite U,V,<-Z.mul_assoc in P. lia.
Qed.
