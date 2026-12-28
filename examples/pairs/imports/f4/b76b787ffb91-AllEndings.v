From Stdlib Require Import Arith List ZArith Lia.
Require Import FalseRows OneSided RowScale PolynomialRows Suffixes WidthCounts PlanTree46.
Require ShortPrice.
Import ListNotations.
Open Scope nat_scope.

Definition admits k w d N r := exists n:nat, N<=n /\ Nat.divide (2^d) (ways n k) /\ n mod 2^w=r.
Definition failsAt k w d N r y :=
  N<=y /\ k<y /\ Nat.divide (2^d) (ways y k) /\ y mod 2^w=r /\ forall b, ways y k<>2^b.
Definition family k w d N r :=
  exists a b:nat, 0<b /\ forall j:nat, failsAt k w d N r (a+b*j).

Theorem family_iff k : 0<k -> forall w d N r, family k w d N r <-> admits k w d 0 r.
Proof.
  intros hk w d N r. split.
  - intros [a [b [_ h]]]. specialize (h 0). exists (a+b*0). unfold failsAt in h. intuition lia.
  - intros [n [_ [p e]]].
    assert (pw:0<2^w) by (pose proof (Nat.pow_nonzero 2 w ltac:(lia));lia).
    exists (later k (2^w) n (N+k)),(step k (2^w) n). split;[now apply step_pos|].
    intro j. replace (later k (2^w) n (N+k)+step k (2^w) n*j)
      with (later k (2^w) n (N+k+j)) by (unfold later;ring).
    destruct (copy _ _ n (N+k+j) hk pw) as [lo [same [_ [[q [_ b]] bad]]]].
    repeat split;[lia|lia| |congruence|apply bad].
    rewrite b. apply Nat.divide_mul_l. exact p.
Qed.

Definition roster : list nat := [7;8;9;11;12;13;14;15;16;17;18;19;20;21;22;23;24;25;26;27;28;29;30;31;32;33;34;35;36;37;38;39;40;41;42;43;44;45;46;93;134;293;355;452].
Definition points : list nat := seq 11 36 ++
  [93;293;646;2*1024+8;3*1024+355;6*1024+9;6*1024+452;9*1024+7].

Definition valid n := Z.eqb (poly 46 (Z.of_nat n) mod bits (42+11)) 0.
Lemma checked : forallb valid points=true.
Proof. vm_compute;reflexivity. Qed.

Lemma certificate : length roster=44 /\ NoDup roster /\
    forall r, In r roster -> admits 46 9 11 0 r.
Proof.
  split;[reflexivity|]. split.
  - unfold roster. repeat constructor;cbn;lia.
  - assert (each : forallb (fun r => existsb (fun n => n mod 2^9=?r) points) roster=true)
       by (vm_compute;reflexivity).
    intros r h. apply (proj1 (forallb_forall _ _) each) in h.
    apply existsb_exists in h. destruct h as [n [m b]]. apply Nat.eqb_eq in b.
    exists n. split;[lia|]. split;[|assumption].
    apply (proj1 (transfer 46 42 n 11 ltac:(exists ((fact 46 / bits 42)/2)%Z;vm_compute;reflexivity))).
    apply Z.mod_divide;[apply nonzero|]. apply Z.eqb_eq. exact (proj1 (forallb_forall _ _) checked n m).
Qed.

Lemma total d N : 11<=d -> positions 46 9 d N 44.
Proof.
  intro h. apply row46.
  assert (fixed:forever plan46 9 11 44).
  { apply (proj1 (wide _ _ _ _ _ clean46 (le_n _))). vm_compute;reflexivity. }
  specialize (fixed (d-11)). now replace (11+(d-11)) with d in fixed by lia.
Qed.

Lemma roster_at d N : 11<=d -> exists xs, length xs=44 /\ NoDup xs /\
    forall r, In r xs <-> admits 46 9 d N r.
Proof.
  intro h. destruct (listed _ _ _ (total d N h)) as [xs [len [nd t]]].
  exists xs. split;[exact len|]. split;[exact nd|]. intro r. rewrite t.
  unfold admits. split;[intros [n [[a b] c]]|intros [n [a [b c]]]];exists n;auto.
Qed.

Lemma back (xs ys:list nat) : length xs=44 -> length ys=44 -> NoDup xs ->
    incl xs ys -> incl ys xs.
Proof.
  intros a b c p r h. destruct (in_dec Nat.eq_dec r xs) as [v|v];[exact v|].
  assert (X:NoDup (r::xs)) by (constructor;assumption).
  assert (T:incl (r::xs) ys) by (intros z [<-|m];[exact h|apply p;assumption]).
  pose proof (NoDup_incl_length X T). cbn [length] in *. lia.
Qed.

Lemma stronger a b N r : a<=b -> admits 46 9 b N r -> admits 46 9 a 0 r.
Proof.
  intros h [n [_ [[m e] p]]]. exists n. split;[lia|]. split;[|exact p].
  exists (m*2^(b-a)). rewrite e,<-Nat.mul_assoc, <-Nat.pow_add_r. f_equal. f_equal. lia.
Qed.

Theorem exact46 d : 11<=d -> forall N r, admits 46 9 d N r <-> In r roster.
Proof.
  intros h N r.
  destruct certificate as [L [H P]].
  destruct (roster_at 11 0 (le_n _)) as [base [A [_ U]]].
  destruct (roster_at d N h) as [xs [B [D V]]].
  assert (p:incl roster base) by (intros i hi;apply U;now apply P).
  assert (q:incl xs base) by (intros i hi;apply U;apply (stronger 11 d N i h);now apply V).
  rewrite <-V. split.
  - intro i. exact (back _ _ L A H p _ (q _ i)).
  - intro i. exact (back _ _ B A D q _ (p _ i)).
Qed.

Theorem every46 d : 11<=d -> forall N r,
   family 46 9 d N r <-> In r roster.
Proof. intros h N r. rewrite family_iff by lia. exact (exact46 d h 0 r). Qed.

Theorem persistent r : (forall d N,family 46 9 d N r) <-> In r roster.
Proof.
  split;[intro H; apply (proj1 (every46 11 (le_n _) 0 r));apply H|].
  intros h d N. apply (proj2 (family_iff 46 ltac:(lia) 9 d N r)).
  apply (stronger d (d+11) 0 r ltac:(lia)). now apply (proj2 (exact46 (d+11) ltac:(lia) 0 r)).
Qed.

(* Apply the divisibility bound before specializing the exponent. *)
Lemma hit_admits k n d : hit n k -> d<=2*k -> admits k 9 d 0 (n mod 512).
Proof.
  intros h low. exists n. split;[lia|]. split;[|reflexivity].
  destruct (proj2 (ShortPrice.half_count n k h)) as [m e].
  exists (m*2^(2*k-d)). unfold OddArithmetic.power in e.
  rewrite e,<-Nat.mul_assoc,<-Nat.pow_add_r. f_equal. f_equal. lia.
Qed.

Theorem genuine n : hit n 46 -> In (n mod 512) roster.
Proof.
  intro h. exact (proj1 (exact46 11 (le_n _) 0 (n mod 512)) (hit_admits 46 n 11 h ltac:(lia))).
Qed.
