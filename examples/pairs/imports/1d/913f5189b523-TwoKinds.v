From Stdlib Require Import Arith PeanoNat ZArith Lia List Classical_Prop.
Require Import RateSteps CountGate AdmitMore.
Require RowScale ShortSurvey.
Import ListNotations.
Open Scope nat_scope.

Definition total k := if k=?46 then 44 else k.
Definition even k := k mod 2 = 0.
Definition ceiling k := if k mod 2 =? 0 then S (total k) else 1.
Definition firstPage k := forall n, (level n<32770)%Z -> hit n k -> n=2*k+1.
Definition earlier k := forall n, (level n < head (Z.of_nat k))%Z -> hit n k -> n=2*k+1.
Definition panel k := even k -> firstPage k /\ dataAt k (total k).
Definition late k n := (head (Z.of_nat k)<=level n)%Z.
Definition twoKinds k b (P:nat->Prop) :=
  forall s f:list nat, NoDup s -> NoDup f ->
    (forall n, In n s -> P n /\ hit n k) ->
    (forall n, In n f -> miss k n) -> length s+length f<=b.

Theorem combined k b (p:16<=k) (obs:dataAt k b) :
    twoKinds k b (late k).
Proof.
  intros s f ns nf yes no. rewrite <-length_app. apply (seating _ _ p obs).
  - apply NoDup_app;auto. intros n hs hf. exact (proj2 (no n hf) (proj2 (yes n hs))).
  - intros n m. apply in_app_iff in m. destruct m as [m|m].
    + apply from31;auto. apply hit_paid;[assumption|apply (yes n m)|apply (yes n m)].
    + apply (no n m).
Qed.

Theorem whole k b (p:16<=k) (obs:dataAt k b) (early:earlier k) :
    twoKinds k (S b) (fun _=>True).
Proof.
  intros s f ns nf yes no.
  assert (test:forall n, In n s -> n<>2*k+1 -> late k n /\ hit n k).
  { intros n m e. pose proof (proj2 (yes n m)) as h. split;[|assumption].
    unfold late. destruct (Z_lt_ge_dec (level n) (head (Z.of_nat k)));[|lia].
    exfalso; apply e,early;auto. }
  destruct (in_dec Nat.eq_dec (2*k+1) s) as [present|absent].
  - apply in_split in present. destruct present as [l [r eq]]. subst s.
    destruct (NoDup_remove _ _ _ ns) as [dist missing].
    assert (within:length (l++r)+length f<=b).
    { apply (combined _ _ p obs);auto.
      intros n m. apply test.
      - rewrite in_app_iff. rewrite in_app_iff in m. cbn;tauto.
      - intro same. subst n;tauto. }
    rewrite length_app in *. cbn;lia.
  - apply Nat.le_le_succ_r. apply (combined _ _ p obs);auto.
    intros n m. apply test;auto. intro eq;subst;tauto.
Qed.

Lemma sheet k (p:16<=k) (q:k<=64) (e:even k) (obs:panel k) :
    twoKinds k (ceiling k) (fun _=>True).
Proof.
  specialize (obs e). destruct obs as [a r]. unfold ceiling. unfold even in e.
  rewrite e, Nat.eqb_refl. apply (whole k _ p r).
  intros n l h. apply a;[|assumption].
  assert (bound:(Z.log2 (Z.of_nat k)<7)%Z).
  { apply (proj1 (Z.log2_lt_pow2 (Z.of_nat k) 7 ltac:(lia))). change (Z.of_nat k<128)%Z. lia. }
  unfold head in l. nia.
Qed.

Lemma sample k (p:16<=k) (q:k<=64) (obs:panel k) :
    small (fun n=>hit n k) (ceiling k).
Proof.
  intros xs nd h. destruct (Nat.eq_dec (k mod 2) 0) as [e|e].
  - replace (length xs) with (length xs+length (@nil nat)) by (cbn;lia).
    apply (sheet k p q e obs);[exact nd|constructor| |].
    + intros n m;split;auto.
    + intros n [].
  - assert (r:exists i,k=2*i+1).
    { pose proof (Nat.div_mod k 2 ltac:(lia)).
      pose proof (Nat.mod_upper_bound k 2 ltac:(lia)). exists (k/2). lia. }
    assert (s:k<=63) by (destruct r;lia).
    unfold ceiling. destruct (Nat.eqb_spec (k mod 2) 0) as [bad|ne];[contradiction|].
    change (length xs<=length [2*k+1]).
    apply NoDup_incl_length;[exact nd|]. intros n m. left. symmetry.
    apply (proj1 (ShortSurvey.only k n ltac:(lia) s r)). exact (h n m).
Qed.

(* Only this conversion from sample bounds to a complete roster is classical. *)
Definition account (P:nat->Prop) b :=
  exists xs:list nat, NoDup xs /\ length xs<=b /\ forall n, In n xs <-> P n.

Lemma complete (P:nat->Prop) b (s:small P b) : account P b.
Proof.
  induction b as [|b ih].
  - exists [];split;[constructor|split;[cbn;lia|]].
    intro n;split;[intros []|]. intro hn.
    assert (u:length [n]<=0).
    { apply s. constructor;[auto|constructor]. intros t [<-|[]];assumption. }
    cbn in u;lia.
  - destruct (classic (exists xs,NoDup xs /\ length xs=S b /\ forall n,In n xs -> P n))
      as [[xs [nd [eq ok]]]|none].
    + exists xs;split;[assumption|split;[lia|]].
      intro n;split;[auto|]. intro hn. destruct (in_dec Nat.eq_dec n xs);[assumption|].
      assert (u:length (n::xs)<=S b).
      { apply s. constructor;auto. intros t [<-|m];auto. }
      cbn in u;lia.
    + assert (bound:small P b).
      { intros xs nd ok. pose proof (s _ nd ok).
        destruct (Nat.eq_dec (length xs) (S b));[exfalso;apply none;exists xs;auto|lia]. }
      destruct (ih bound) as [xs [nd [size h]]]. exists xs;split;[assumption|split;[lia|assumption]].
Qed.

Theorem full k (p:16<=k) (q:k<=64) (obs:panel k) :
    hit (2*k+1) k /\ account (fun n=>hit n k) (ceiling k).
Proof. split;[apply RowScale.halfway|apply complete,sample;assumption]. Qed.

Open Scope Z_scope.
Definition prog k t := Z.of_nat k=1082027908414798+2^53*Z.of_nat t.
Definition old k :=
  let x:=Z.of_nat k in let y:=Z.log2 x in let samples:=(y+3)*x in
  let h:=(3*samples+4)*(2*x)+2*samples+2 in
  let short:=(13*x+1)*(2*y+5)+2 in let bits:=7*short/2+1 in
  let wr:=13*x+2*bits+2*((Z.log2 (13*x)+3)*(13*x))+1 in
  Z.max h (Z.max (8*short) (wr+2)).

Lemma before k (p:(16<=k)%nat) : head (Z.of_nat k)<old k.
Proof.
  set (x:=Z.of_nat k).
  assert (a:16<=x) by (unfold x;lia).
  pose proof (Z.log2_nonneg x) as l.
  unfold head,old. fold x.
  eapply Z.lt_le_trans;[|apply Z.le_max_l].
  assert (q:0<=(x-16)*x*(Z.log2 x+3)) by (apply Z.mul_nonneg_nonneg;nia). nia.
Qed.

Lemma large k t (p:prog k t) : 33554432<=Z.of_nat k.
Proof. unfold prog in p. change (2^53) with 9007199254740992 in p. lia. Qed.

Lemma oldCap k t (p:prog k t) (obs:dataAt k (k-4)%nat) :
    forall s:list nat, NoDup s -> (forall n, In n s -> old k<=level n /\ hit n k) ->
      (length s+4<=k)%nat.
Proof.
  pose proof (large _ _ p) as big. assert (hi:(16<=k)%nat) by lia.
  intros s ns ys. pose proof (before k hi).
  assert (u:(length s<=k-4)%nat).
  { apply (seating k _ hi obs);auto.
    intros n m. destruct (ys n m). apply from31;auto. apply hit_paid;auto;lia. }
  lia.
Qed.
