From Stdlib Require Import List Permutation Bool Arith PeanoNat ZArith Lia Classical_Prop Classical_Pred_Type.
Require PublicCounter VoteOverlap.
Module P := PublicCounter.
Import ListNotations.

Definition eqN (a b : nat) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allMap (f : (nat -> nat) -> Prop) := forall p, f p.
Definition W := nat->nat.
Definition ZN := Z.of_nat.
Definition M := P.unit.
Definition step (b:nat) := (2^b)%nat.
Open Scope Z_scope.
Definition divs b (x:Z) := exists t:Z,x=M b*t.
Definition cubic (x:Z) := x*x*x+5*x+6.
Definition deriv (x:Z) := 3*x*x+5.
Definition test b (x:Z) := Z.eqb (x mod M b) 0.
Definition yes b y n := test (S b) (cubic (ZN n) - 6*ZN y).
Definition count b y := length (filter (yes b y) (seq 0 (step (S b)))).
Definition coherentInput (s:W) := forall i j, (i<=j)%nat -> divs i (ZN (s j)-ZN (s i)).
Definition matchesDigits (s t:W) := forall i,divs i (ZN (s i)-ZN (t i)).
Definition steady (s:W) := exists b c:nat, (0<b)%nat /\ forall k,(b<=k)%nat ->
  forall y, divs b (ZN y-ZN (s b)) -> count k y=c.
Fixpoint centre (b:nat) : nat :=
 match b with
 | O=>1%nat
 | S j=>let z:=centre j in
   if test (j+4)%nat (deriv (ZN z)) then z else (z+step (j+2))%nat
 end.
Definition representative b z := Z.to_nat (z mod M b).
Definition lead b := representative b (P.row (centre b) 4).
Definition reverseDigits b := representative b (2-P.row (centre b) 4).
Close Scope Z_scope.

Definition ClassesLaw : Prop :=
allMap (fun s => implies (coherentInput s)
  (iffP (negP (steady s)) (either (matchesDigits s lead) (matchesDigits s reverseDigits))))
.

Definition WitnessLaw : Prop :=
both (both (coherentInput lead) (negP (steady lead)))
     (both (coherentInput reverseDigits) (negP (steady reverseDigits)))
.

Definition SplitLaw : Prop :=
both (eqN (lead 2) 2) (eqN (reverseDigits 2) 0)
.

Open Scope Z_scope.

Lemma mag b : 0<M b.
Proof. apply P.positive. Qed.
Lemma double b : M (S b)=2*M b.
Proof. apply P.unit_step. Qed.
Lemma times a b : M (a+b)%nat=M a*M b.
Proof. unfold M,P.unit,P.pow. now rewrite Nat.pow_add_r,Nat2Z.inj_mul. Qed.
Lemma scale a b : (a<=b)%nat -> exists t,M b=M a*t.
Proof.
  intro h. exists (M (b-a)%nat). rewrite <-times. f_equal; lia.
Qed.
Lemma small a b z : (a<=b)%nat -> divs b z -> divs a z.
Proof.
  intros le [r e]. destruct (scale a b le) as [s h]. exists (s*r). rewrite e,h. ring.
Qed.
Lemma add b a c : divs b a -> divs b c -> divs b (a+c).
Proof. intros [x e] [y f];exists (x+y). rewrite e,f;ring. Qed.
Lemma sub b a c : divs b a -> divs b c -> divs b (a-c).
Proof. intros [x e] [y f];exists (x-y). rewrite e,f;ring. Qed.
Lemma mul b a c : divs b a -> divs b (a*c).
Proof. intros [x e];exists (x*c). rewrite e;ring. Qed.
Lemma chain b x y z : divs b (x-y) -> divs b (y-z) -> divs b (x-z).
Proof. intros [v e] [w f]. exists (v+w). rewrite Z.mul_add_distr_l; lia. Qed.
Lemma rev b x y : divs b (x-y) -> divs b (y-x).
Proof. intros [v e]. exists (-v). nia. Qed.
Lemma same b x : divs b (x-x).
Proof. exists 0;ring. Qed.
Lemma self b : divs b (M b).
Proof. exists 1;ring. Qed.
Lemma check b x : test b x=true <-> divs b x.
Proof.
  unfold test,divs. rewrite Z.eqb_eq,Z.mod_divide by (pose proof (mag b);lia).
  split; intros [r e]; exists r; nia.
Qed.
Lemma cancellation b x : divs (S b) (6*x) <-> divs b x.
Proof.
  split.
  - induction b as [|b ih]; intro h; [exists x;change (x=1*x);ring|].
    destruct (ih (small (S b) (S (S b)) _ ltac:(lia) h)) as [t e].
    destruct h as [s f]. rewrite !double in f.
    assert (eq:3*t=2*s).
    { apply (Z.mul_reg_r _ _ (M b) ltac:(pose proof (mag b);lia)). nia. }
    exists (s-t). rewrite double,e. nia.
  - intros [r e]. exists (3*r). rewrite double,e; ring.
Qed.
Lemma odd b x : divs (S b) (2*x) <-> divs b x.
Proof.
  split; intros [t e];exists t;[rewrite double in e|rewrite double];lia.
Qed.

Lemma expand b x y : divs b (x-y) -> divs b (cubic x - cubic y).
Proof.
  intro v. replace (cubic x-cubic y) with ((x-y)*(x*x+x*y+y*y+5)) by (unfold cubic;ring).
  now apply mul.
Qed.
Lemma smooth b x y : divs b (x-y) -> divs b (deriv x - deriv y).
Proof.
  intro v. replace (deriv x-deriv y) with ((x-y)*(3*x+3*y)) by (unfold deriv;ring).
  now apply mul.
Qed.
Lemma sample b z : divs b (z-ZN (representative b z)).
Proof.
  unfold representative, ZN. pose proof (mag b) as v.
  pose proof (Z.mod_pos_bound z _ v). rewrite Z2Nat.id by lia.
  exists (z/M b). pose proof (Z.div_mod z (M b) ltac:(lia)). lia.
Qed.
Lemma six n : cubic (ZN n)=6*P.row n 4.
Proof.
  assert (bank: 2*P.row n 2=2*(ZN n+1) /\
   2*P.row n 3=ZN n*ZN n+ZN n+2 /\ cubic (ZN n)=6*P.row n 4).
  { induction n; [repeat split; reflexivity|].
    change (2*(P.row n 2+P.row n 1)=2*(ZN (S n)+1) /\
      2*(P.row n 3+P.row n 2)=ZN (S n)*ZN (S n)+ZN (S n)+2 /\
      cubic (ZN (S n))=6*(P.row n 4+P.row n 3)).
    unfold ZN,cubic in *. rewrite P.row1,Nat2Z.inj_succ. destruct IHn as [a [b c]]. repeat split; nia. }
  tauto.
Qed.

Lemma parity z : (exists t,z=2*t) \/ (exists t,z=2*t+1).
Proof.
  pose proof (Z.div_mod z 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound z 2 ltac:(lia)).
  destruct (Z.eq_dec (z mod 2) 0); [left|right]; exists (z/2);lia.
Qed.
Lemma strip b z t : divs b (z*(2*t+1)) -> divs b z.
Proof.
  induction b; intro h; [exists z;change (z=1*z);ring|].
  destruct (IHb (small b (S b) _ ltac:(lia) h)) as [r e].
  destruct h as [q h]. rewrite double in h.
  assert (eq:r*(2*t+1)=2*q).
  { apply (Z.mul_reg_l _ _ (M b) ltac:(pose proof (mag b);lia)). rewrite e in h. nia. }
  exists (q-r*t). rewrite double,e. nia.
Qed.
Definition mid b := ZN (centre b).
Lemma Zstep b : ZN (step b)=M b.
Proof. reflexivity. Qed.

Lemma move b : mid (S b)=mid b \/ mid (S b)=mid b+M (b+2)%nat.
Proof.
  unfold mid. cbn [centre].
  destruct (test (b+4)%nat (deriv (ZN (centre b)))); [now left|].
  right. unfold ZN. rewrite Nat2Z.inj_add. reflexivity.
Qed.
Lemma sign b : exists q,mid b=4*q+1.
Proof.
  induction b as [|b [q e]];[exists 0;reflexivity|].
  destruct (move b) as [a|a];[exists q;lia|].
  exists (q+M b). rewrite times in a. change (mid (S b)=mid b+M b*4) in a. lia.
Qed.

Lemma deep b : divs (b+3)%nat (deriv (mid b)).
Proof.
  induction b; [exists 1;reflexivity|].
  destruct IHb as [q ih].
  replace (S b+3)%nat with (b+4)%nat by lia.
  change (divs (b+4)%nat (deriv (ZN (centre (S b))))).
  cbn [centre]. fold (mid b).
  destruct (test (b+4)%nat (deriv (mid b))) eqn:t.
  - now apply check.
  - unfold ZN at 1. rewrite Nat2Z.inj_add. fold (ZN (centre b)). fold (mid b). fold (ZN (step (b+2)%nat)). rewrite Zstep.
    assert (no:~divs (b+4)%nat (deriv (mid b))) by (intro d;apply check in d;congruence).
    destruct (parity q) as [[r even]|[r odd]].
    + exfalso. apply no. exists r. rewrite ih, even,!times.
      change (M b*8*(2*r)=M b*16*r). ring.
    + destruct (sign b) as [a e].
      exists (r+6*a+2+3*M b).
      unfold deriv in *. rewrite !times in ih |- *.
      change (3*mid b*mid b+5=M b*8*q) in ih.
      rewrite (times b 4).
      change (3*(mid b+M b*4)*(mid b+M b*4)+5=M b*16*(r+6*a+2+3*M b)).
      rewrite odd in ih. rewrite e in ih |- *. nia.
Qed.

Definition place (side:bool) b := if side then mid b else -mid b.
Definition speech (side:bool) := if side then lead else reverseDigits.
Definition near b z y := divs (S b) (cubic z - 6*ZN y).

Lemma at_root side b : near b (place side b) (speech side b).
Proof.
  unfold near,place,speech. destruct side.
  - unfold mid,lead. rewrite six. rewrite <-Z.mul_sub_distr_l. apply cancellation,sample.
  - unfold mid,reverseDigits.
    replace (cubic (-ZN (centre b))) with (12-cubic (ZN (centre b))) by (unfold cubic;ring).
    rewrite six. replace (12-6*P.row (centre b) 4) with (6*(2-P.row (centre b) 4)) by ring.
    rewrite <-Z.mul_sub_distr_l. apply cancellation,sample.
Qed.

Lemma read_equal b z x y : near b z x -> near b z y -> divs b (ZN x-ZN y).
Proof.
  intros h g. apply cancellation.
  replace (6*(ZN x-ZN y)) with ((cubic z-6*ZN y)-(cubic z-6*ZN x)) by ring.
  now apply sub.
Qed.
Lemma transport b z x y : divs b (ZN x-ZN y) -> near b z x -> near b z y.
Proof.
  intros h g. unfold near.
  replace (cubic z-6*ZN y) with ((cubic z-6*ZN x)+6*(ZN x-ZN y)) by ring.
  apply add; [assumption|now apply cancellation].
Qed.
Lemma point_step b z t x : divs (S b) (cubic t-cubic z) -> near b z x -> near b t x.
Proof. unfold near. intros e h. apply (chain _ _ (cubic z));assumption. Qed.
Lemma nested side i j : (i<=j)%nat -> divs (S i) (place side j - place side i).
Proof.
  intro l. induction l;[apply same|].
  apply (chain _ _ (place side m)); [|assumption].
  apply (small _ (m+2)%nat); [lia|]. destruct (move m) as [e|e];unfold place;rewrite e.
  - apply same.
  - destruct side.
    + exists 1;ring.
    + exists (-1);ring.
Qed.
Lemma coherent side : coherentInput (speech side).
Proof.
  intros i j le. apply (read_equal i (place side i)).
  - apply (point_step _ (place side j)).
    + apply expand, rev, nested;assumption.
    + apply (small _ (S j)); [lia|apply at_root].
  - apply at_root.
Qed.

Lemma one_side b z : (exists t,z=4*t+1) -> divs (b+3)%nat (deriv z) ->
 divs (S b) (z - mid b).
Proof.
  intros [t e] strong. destruct (sign b) as [u f].
  pose proof (sub _ _ _ strong (deep b)) as h.
  unfold deriv in h. rewrite e,f in h |- *.
  apply (strip _ _ 1).
  apply (strip _ _ (t+u)).
  apply odd. apply (small _ (b+3)%nat);[lia|].
  replace (2*((4*t+1-(4*u+1))*(2*1+1)*(2*(t+u)+1)))
      with (3*(4*t+1)*(4*t+1)+5-(3*(4*u+1)*(4*u+1)+5)) by ring. exact h.
Qed.

Lemma direction z : divs 1 (deriv z) -> exists side:bool,
   exists q,(if side then z else -z)=4*q+1.
Proof.
  intros [k h]. change (3*z*z+5=2*k) in h.
  destruct (parity z) as [[t e]|[t e]].
  - rewrite e in h. assert (5=2*(k-6*t*t)) by nia. lia.
  - destruct (parity t) as [[s u]|[s u]].
    + exists true,s;lia.
    + exists false,(-s-1);lia.
Qed.

Lemma selected z b (side:bool) :
 (exists q,(if side then z else -z)=4*q+1) ->
 divs (b+3)%nat (deriv z) ->
 divs (S b) (cubic z - cubic (place side b)).
Proof.
  intros l h. apply expand. unfold place. destruct side.
  - apply one_side;auto.
  - assert (v:divs (S b) (-z-mid b)).
    { apply one_side; [assumption|]. replace (deriv (-z)) with (deriv z) by (unfold deriv;ring). exact h. }
    destruct v as [k v]. exists (-k);nia.
Qed.

Lemma ordinary s : coherentInput s -> ~matchesDigits s lead -> ~matchesDigits s reverseDigits ->
  exists d, (0<d)%nat /\
  forall y z, divs d (ZN y-ZN (s d)) -> near d z y -> ~divs d (deriv z).
Proof.
  unfold matchesDigits. intros stream p q.
  apply not_all_ex_not in p as [a plus]. apply not_all_ex_not in q as [b minus].
  set (d:=(a+b+3)%nat). exists d. split; [unfold d;lia|].
  intros y z follows close root.
  assert (tie:forall (side:bool) i, (i+3<=d)%nat -> (exists u,(if side then z else -z)=4*u+1) ->
    divs i (ZN (s i)-ZN (speech side i))).
  { intros side i l sign_.
    apply (read_equal i z).
    - apply (transport _ _ y).
      + apply (chain _ _ (ZN (s d))); [apply (small _ d); [lia|exact follows]|apply stream;lia].
      + apply (small _ (S d));[lia|exact close].
    - apply (point_step _ (place side i)).
      + apply selected; [assumption|apply (small _ d);auto].
      + apply at_root. }
  destruct (direction z (small 1 d _ ltac:(unfold d;lia) root)) as [[] side].
  - apply plus. exact (tie true a ltac:(unfold d;lia) side).
  - apply minus. exact (tie false b ltac:(unfold d;lia) side).
Qed.

Fixpoint level (d:nat) z :=
  match d with O=>O | S n=>if test (S n) (deriv z) then S n else level n z end.
Lemma bounded d z : (level d z<=d)%nat.
Proof. induction d; [reflexivity|]. cbn [level]. destruct test; lia. Qed.
Lemma order d z : divs (level d z) (deriv z) /\
  (~divs d (deriv z) -> exists q,deriv z=M (level d z)*(2*q+1)).
Proof.
  induction d; [split;[exists (deriv z);change (deriv z=1*deriv z);ring |] |].
  { intro e. exfalso. apply e. exists (deriv z). change (deriv z=1*deriv z);ring. }
  cbn [level]. destruct (test (S d) (deriv z)) eqn:h.
  - apply check in h. split; [assumption|tauto].
  - destruct IHd as [ok low]. split; [exact ok|]. intro bad.
    destruct (test d (deriv z)) eqn:p.
    + apply check in p as [u eq]. assert (same_:level d z=d).
      { destruct d; [reflexivity|]. cbn [level]. assert (test (S d) (deriv z)=true) by (apply check;now exists u).
        now rewrite H. }
      rewrite same_. destruct (parity u) as [[t a]|[t a]].
      * exfalso. apply bad. exists t. rewrite double,eq,a;ring.
      * exists t. now rewrite eq,a.
    + apply low. intro q. now apply check in q;congruence.
Qed.

Lemma level_same d z t : divs d (z-t) -> level d z=level d t.
Proof.
  induction d; [reflexivity|]. intro e. cbn [level].
  pose proof (smooth _ _ _ e) as eq.
  destruct (test (S d) (deriv z)) eqn:x, (test (S d) (deriv t)) eqn:y;
   try reflexivity.
  - apply check in x. assert (test (S d) (deriv t)=true).
    { apply check. replace (deriv t) with (deriv z-(deriv z-deriv t)) by ring.
      now apply sub. }
    congruence.
  - apply check in y. assert (test (S d) (deriv z)=true).
    { apply check. replace (deriv z) with (deriv z-deriv t+deriv t) by ring.
      now apply add. }
    congruence.
  - apply IHd. apply (small _ (S d)); auto.
Qed.

Definition stride d b z := (S b-level d z)%nat.
Definition bump d b n := (n+step (stride d b (ZN n)))%nat.
Definition shuffle d b n := (bump d b n mod step (S (S b)))%nat.

Lemma jump d b z : (2*d<=b)%nat -> ~divs d (deriv z) ->
 divs (S (S b)) (cubic (z+M (stride d b z))-cubic z-M (S b)).
Proof.
  intros deep_ off. destruct (proj2 (order d z) off) as [p slope].
  set (e:=level d z) in *. set (h:=stride d b z).
  assert (lo:(e<=d)%nat) by apply bounded.
  assert (span:(e+h=S b)%nat) by (unfold h,stride,e in *;lia).
  assert (sq:divs (S (S b)) (M h*M h)).
  { rewrite <-times. apply (small _ (h+h)%nat); [lia|apply self]. }
  change (divs (S (S b)) (cubic (z+M h)-cubic z-M (S b))).
  replace (cubic (z+M h)-cubic z-M (S b))
    with ((deriv z*M h-M (S b))+(M h*M h)*(3*z+M h))
    by (unfold cubic,deriv;ring).
  apply add; [|apply mul;assumption].
  exists p. rewrite slope,(double (S b)).
  replace (M (S b)) with (M e*M h) by (rewrite <-times,span;reflexivity). ring.
Qed.

Lemma reduce n b : divs b (ZN (n mod step b)-ZN n).
Proof.
  pose proof (Nat.div_mod n (step b) ltac:(unfold step;apply Nat.pow_nonzero;lia)) as e.
  apply (f_equal ZN) in e. unfold ZN in e. rewrite Nat2Z.inj_add,Nat2Z.inj_mul in e.
  exists (- ZN (n/step b)). change (ZN (n mod step b)-ZN n=ZN (step b)* -ZN (n/step b)).
  unfold ZN. nia.
Qed.

Lemma keep_level d b n : (2*d<=b)%nat ->
  level d (ZN (shuffle d b n))=level d (ZN n).
Proof.
  intro low. apply level_same. unfold shuffle.
  apply (chain _ _ (ZN (bump d b n))).
  - apply (small _ (S (S b))); [lia|apply reduce].
  - unfold bump. rewrite Nat2Z.inj_add. change (divs d (ZN n+ZN (step (stride d b (ZN n)))-ZN n)). replace (ZN n+ZN (step (stride d b (ZN n)))-ZN n)
      with (M (stride d b (ZN n))) by (rewrite <-Zstep;ring).
    apply (small _ (stride d b (ZN n))).
    + unfold stride. pose proof (bounded d (ZN n)). lia.
    + apply self.
Qed.

Lemma shuffle_jump d b n : (2*d<=b)%nat -> ~divs d (deriv (ZN n)) ->
 divs (S (S b)) (cubic (ZN (shuffle d b n))-cubic (ZN n)-M (S b)).
Proof.
  intros le off. unfold shuffle.
  replace (cubic (ZN (bump d b n mod step (S (S b))))-cubic (ZN n)-M (S b))
    with ((cubic (ZN (bump d b n mod step (S (S b))))-cubic (ZN (bump d b n)))+
          (cubic (ZN (bump d b n))-cubic (ZN n)-M (S b))) by ring.
  apply add; [apply expand,reduce|]. unfold bump.
  unfold ZN at 1. rewrite Nat2Z.inj_add. apply jump;assumption.
Qed.

Lemma shuffle_inj d b i j : (2*d<=b)%nat ->
 (i<step (S (S b)))%nat -> (j<step (S (S b)))%nat ->
 shuffle d b i=shuffle d b j -> i=j.
Proof.
  intros low il jl e.
  assert (k:level d (ZN i)=level d (ZN j)).
  { rewrite <- (keep_level d b i low),<- (keep_level d b j low). congruence. }
  unfold shuffle,bump,stride in e. rewrite k in e.
  set (m:=step (S (S b))) in *.
  set (t:=step (S b-level d (ZN j))%nat) in *.
  pose proof (Nat.div_mod (i+t) m ltac:(lia)) as fi.
  pose proof (Nat.div_mod (j+t) m ltac:(lia)) as fj.
  destruct (Nat.lt_trichotomy ((i+t)/m) ((j+t)/m)) as [lt_|[s|gt]]; nia.
Qed.

Lemma unit_test i x : test i x=true -> test (S i) x=true \/ test (S i) (x+M i)=true.
Proof.
  intro h. apply check in h as [q h]. destruct (parity q) as [[v e]|[v e]].
  - left. apply check. exists v. rewrite double,h,e;ring.
  - right. apply check. exists (v+1). rewrite double,h,e;ring.
Qed.
Definition bit (a:bool) := if a then 1%nat else 0%nat.

Lemma split_read i x y : divs (S i) (y-x-M i) ->
 (bit (test (S i) x) + bit (test (S i) y) = bit (test i x))%nat.
Proof.
  intros [v d]. rewrite double in d. pose proof (mag i) as pos.
  destruct (test (S i) x) eqn:tx, (test (S i) y) eqn:ty, (test i x) eqn:lo; try reflexivity.
  - apply check in tx as [r a]. apply check in ty as [s b]. rewrite double in a,b.
    assert ((2*s-2*r-2*v-1)*M i=0) by nia. apply Z.mul_eq_0 in H; lia.
  - apply check in tx. pose proof (small i (S i) _ ltac:(lia) tx). now apply check in H;congruence.
  - apply check in tx. pose proof (small i (S i) _ ltac:(lia) tx). now apply check in H;congruence.
  - apply check in ty as [r a]. rewrite double in a.
    assert (test i x=true) by (apply check;exists (2*r-2*v-1);nia). congruence.
  - destruct (unit_test _ _ lo) as [bad|bad]; [congruence|].
    apply check in bad as [r a]. rewrite double in a.
    assert (test (S i) y=true) by (apply check;exists (r+v);rewrite double;nia). congruence.
Qed.

Definition regular d y := forall z, near d z y -> ~divs d (deriv z).
Lemma maxim d z : level d z=d <-> divs d (deriv z).
Proof.
  split.
  - intro e. rewrite <-e at 1. apply order.
  - destruct d; [reflexivity|]. intro h. cbn [level]. apply check in h. now rewrite h.
Qed.
Lemma match_yes b y i : yes b y i=true <-> near b (ZN i) y.
Proof. apply check. Qed.
Lemma local_pair d b y i : (2*d<=b)%nat -> regular d y ->
 (bit (yes (S b) y i)+bit (yes (S b) y (shuffle d b i))=bit (yes b y i))%nat.
Proof.
  intros high no. destruct (test d (deriv (ZN i))) eqn:hit.
  - apply check in hit.
    assert (m:forall j k, (d<=k)%nat -> divs d (deriv (ZN j)) -> yes k y j=false).
    { intros j k l root. destruct (yes k y j) eqn:eq;[|reflexivity]. exfalso.
      apply match_yes in eq. apply (no (ZN j));[|exact root]. now apply (small _ (S k));auto;lia. }
    assert (comp:divs d (deriv (ZN (shuffle d b i)))).
    { apply maxim. rewrite keep_level by assumption. now apply maxim. }
    rewrite (m i (S b) ltac:(lia) hit),(m _ (S b) ltac:(lia) comp),(m i b ltac:(lia) hit). reflexivity.
  - unfold yes. apply split_read.
    replace (cubic (ZN (shuffle d b i))-6*ZN y-(cubic (ZN i)-6*ZN y)-M (S b))
      with (cubic (ZN (shuffle d b i))-cubic (ZN i)-M (S b)) by ring.
    apply shuffle_jump;[assumption|]. intro eq. now apply check in eq;congruence.
Qed.

Lemma shuffled d b : (2*d<=b)%nat ->
 let xs:=seq 0 (step (S (S b))) in Permutation (map (shuffle d b) xs) xs.
Proof.
  intros high xs.
  assert (sub:incl (map (shuffle d b) xs) xs).
  { intros y seen. apply in_map_iff in seen as [i [<- mem]]. unfold xs. apply in_seq.
    split; [lia|]. rewrite Nat.add_0_l. apply Nat.mod_upper_bound.
    unfold step;apply Nat.pow_nonzero;lia. }
  apply NoDup_Permutation_bis; [|rewrite length_map;auto|exact sub].
  apply VoteOverlap.coded;[unfold xs;apply seq_NoDup|].
  intros x y p q. unfold xs in *. apply in_seq in p,q. apply shuffle_inj;lia.
Qed.

Lemma sum_pairs d b y : (2*d<=b)%nat -> regular d y -> forall xs,
 (length (filter (yes (S b) y) xs) +
  length (filter (yes (S b) y) (map (shuffle d b) xs)) =
  length (filter (yes b y) xs))%nat.
Proof.
  intros high nice xs. induction xs as [|a xs ih];[reflexivity|].
  pose proof (local_pair d b y a high nice) as step_.
  cbn [map filter].
  destruct (yes (S b) y a), (yes (S b) y (shuffle d b a)),(yes b y a);
    cbn [length bit] in *;lia.
Qed.

Lemma goes b y n : yes b y (step (S b)+n)%nat = yes b y n.
Proof.
  assert (e:divs (S b) (ZN (step (S b)+n)-ZN n)).
  { exists 1. unfold ZN. rewrite Nat2Z.inj_add. change (M (S b)+ZN n-ZN n=M (S b)*1). ring. }
  assert (equiv : yes b y (step (S b)+n)%nat=true <-> yes b y n=true).
  { rewrite !match_yes. split;intro ok.
    - apply (point_step _ _ _ _ (expand _ _ _ (rev _ _ _ e)) ok).
    - apply (point_step _ _ _ _ (expand _ _ _ e) ok). }
  destruct (yes b y (step (S b)+n)%nat), (yes b y n);tauto || intuition congruence.
Qed.
Lemma repeat_count b y k :
 length (filter (yes b y) (seq (step (S b)) k))=length (filter (yes b y) (seq 0 k)).
Proof.
  assert (shift:forall j r, length (filter (yes b y) (seq (step (S b)+r) j))=
       length (filter (yes b y) (seq r j))).
  { induction j;intro r;[reflexivity|]. cbn [seq filter]. rewrite goes,<-Nat.add_succ_r.
    destruct (yes b y r);cbn [length];now rewrite IHj. }
  specialize (shift k 0%nat). now rewrite Nat.add_0_r in shift.
Qed.

Lemma equal_counts (a:nat->bool) xs ys : Permutation xs ys -> length (filter a xs)=length (filter a ys).
Proof.
  intro p. induction p; [reflexivity| | |congruence].
  - cbn [filter]. destruct (a x);cbn [length];congruence.
  - cbn [filter]. destruct (a x),(a y);reflexivity.
Qed.

Lemma fixed_next b d y : (2*d<=b)%nat -> regular d y -> count (S b) y=count b y.
Proof.
  intros high ok. set (xs:=seq 0 (step (S (S b)))).
  pose proof (sum_pairs d b y high ok xs) as h.
  pose proof (shuffled d b high) as perm.
  assert (eq:length (filter (yes (S b) y) (map (shuffle d b) xs))=length (filter (yes (S b) y) xs)).
  { apply equal_counts. exact perm. }
  rewrite eq in h. unfold count. fold xs.
  assert (splitRow: length (filter (yes b y) xs) = (count b y+count b y)%nat).
  { unfold xs,count.
    replace (step (S (S b))) with (step (S b)+step (S b))%nat
      by (unfold step;rewrite (Nat.pow_succ_r' 2 (S b));lia).
    rewrite seq_app,filter_app,length_app,Nat.add_0_l,repeat_count. reflexivity. }
  rewrite splitRow in h. unfold count in h. lia.
Qed.

Lemma identical k x y : divs k (ZN x-ZN y) -> count k x=count k y.
Proof.
  intro eq. unfold count.
  generalize (seq 0 (step (S k))) as ns. intro ns. induction ns as [|a l ih];[reflexivity|].
  assert (agree:yes k x a=true <-> yes k y a=true).
  { rewrite !match_yes. split; [apply transport|apply transport]; auto; apply rev;assumption. }
  cbn [filter]. destruct (yes k x a),(yes k y a);cbn [length];intuition congruence.
Qed.

Lemma fixed s : coherentInput s -> ~matchesDigits s lead -> ~matchesDigits s reverseDigits -> steady s.
Proof.
  intros stream no other. destruct (ordinary _ stream no other) as [d [pos off]].
  set (k:=(2*d)%nat).
  exists k,(count k (s k)). split;[unfold k;lia|].
  intros b high y base.
  assert (nice:regular d y).
  { intros z hit. apply (off y z);[|assumption]. apply (chain _ _ (ZN (s k))).
    - apply (small _ k); [unfold k;lia|assumption].
    - apply stream;unfold k;lia. }
  induction high as [|b high ih]; [apply identical;assumption|].
  rewrite (fixed_next b d y high nice);assumption.
Qed.

(* Critical positions have arbitrarily many lifts. *)
Lemma flat h x z : divs h (x-z) -> divs h (deriv z) ->
 divs (h+h)%nat (cubic x-cubic z).
Proof.
  intros [t e] [u d].
  exists (t*u+t*t*(2*z+x)). rewrite times.
  replace (cubic x-cubic z) with ((x-z)*deriv z+(x-z)*(x-z)*(2*z+x))
     by (unfold cubic,deriv;ring).
  rewrite e,d;ring.
Qed.

Lemma grow b h y z : (S b=h+h)%nat -> near b z y -> divs h (deriv z) ->
 (step h<=count b y)%nat.
Proof.
  intros span close critical.
  pose (r:=representative h z). pose (make:=fun i=>(r+i*step h)%nat).
  assert (p: (r<step h)%nat).
  { pose proof (Z.mod_pos_bound z _ (mag h)). unfold r,representative,M,P.unit,P.pow,step in *;lia. }
  assert (sub:incl (map make (seq 0 (step h))) (filter (yes b y) (seq 0 (step (S b))))).
  { intros j mem. apply in_map_iff in mem as [i [<- li]]. apply in_seq in li.
    apply filter_In. split.
    - apply in_seq. unfold make. rewrite span. unfold step in *. rewrite Nat.pow_add_r;nia.
    - apply match_yes. apply (point_step _ z); [|assumption].
      rewrite span. apply flat; [|assumption].
      apply (chain _ _ (ZN r)).
      + exists (ZN i). unfold make,ZN. rewrite Nat2Z.inj_add,Nat2Z.inj_mul.
        change (ZN r + ZN i * M h - ZN r=M h*ZN i). ring.
      + apply rev. apply sample. }
  assert (nd : NoDup (map make (seq 0 (step h)))).
  { apply VoteOverlap.coded; [apply seq_NoDup|].
    unfold make. intros i j _ _ e. nia. }
  pose proof (NoDup_incl_length nd sub) as fits. rewrite length_map,length_seq in fits. exact fits.
Qed.

Lemma diverges s side : coherentInput s -> matchesDigits s (speech side) -> ~steady s.
Proof.
  intros stream shape [k [c [pos cost]]].
  set (h:=(k+c+1)%nat). set (b:=(h+h-1)%nat).
  assert (width:(S b=h+h)%nat) by (unfold b,h;lia).
  assert (big:(k<=b)%nat) by (unfold b,h;lia).
  assert (lots:(c<step h)%nat).
  { assert (enough:forall i,(i<step i)%nat).
    { intro i;unfold step;induction i;[cbn;lia|rewrite Nat.pow_succ_r';lia]. }
    pose proof (enough h). unfold h in *;lia. }
  specialize (cost b big (s b) (stream k b big)).
  assert (critical : divs h (deriv (place side b))).
  { unfold place. destruct side.
    - apply (small _ (b+3)%nat);[lia|apply deep].
    - replace (deriv (-mid b)) with (deriv (mid b)) by (unfold deriv;ring).
      apply (small _ (b+3)%nat);[lia|apply deep]. }
  assert (close:near b (place side b) (s b)).
  { exact (transport b _ _ _ (rev _ _ _ (shape b)) (at_root side b)). }
  pose proof (grow _ _ _ _ width close critical). lia.
Qed.

Theorem classes_law : ClassesLaw.
Proof.
  intros s stream. split.
  - intro fail. apply NNPP. intro neither.
    apply fail, fixed;[assumption|intro yes;apply neither;now left|intro yes;apply neither;now right].
  - intros [left_|right_].
    + apply (diverges s true stream left_).
    + apply (diverges s false stream right_).
Qed.
Theorem witness_law : WitnessLaw.
Proof.
  split;split.
  - exact (coherent true).
  - exact (diverges _ true (coherent true) (fun b=>same b _)).
  - exact (coherent false).
  - exact (diverges _ false (coherent false) (fun b=>same b _)).
Qed.
Theorem split_law : SplitLaw.
Proof. vm_compute;auto. Qed.
