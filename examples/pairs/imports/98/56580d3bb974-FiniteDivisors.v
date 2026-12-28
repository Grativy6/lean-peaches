From Stdlib Require Import ZArith Lia List Bool Arith MSets.MSetPositive.
Require FlatRoster DeeperRows RowScale.
Import ListNotations.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram.
Require Import AllExponents.
Local Open Scope nat_scope.

(* A finite tree or list cannot see beyond some largest divisor. *)
Definition resolves m h :=
 forall b c,observed m b -> observed m c ->
  (forall d,d<=h -> (Nat.divide d b <-> Nat.divide d c)) -> b mod m=c mod m.

Fixpoint multiple h := match h with O=>1 | S j=>S j*multiple j end.
Lemma positive h : 0<multiple h.
Proof. induction h;cbn [multiple];nia. Qed.
Lemma includes h d : 0<d<=h -> Nat.divide d (multiple h).
Proof.
  induction h;intros u;[lia|]. cbn [multiple].
  destruct (Nat.eq_dec d (S h));[subst;apply Nat.divide_factor_l|].
  apply Nat.divide_mul_r,IHh;lia.
Qed.
(* The elementary stripping step is adapted from the #071 PascalMultiple proof. *)
Lemma peel p b (pr:D.prime p) (pos:0<b) :
    exists k r,b=p^k*r /\ ~Nat.divide p r.
Proof.
  induction b using lt_wf_ind.
  destruct (F.divides p b pr) as [[r E]|no].
  - pose proof (proj1 pr).
    destruct (H r ltac:(nia) ltac:(nia)) as [k [w [eq a]]].
    exists (S k),w;split;[rewrite Nat.pow_succ_r';nia|easy].
  - exists 0,b;split;[cbn;lia|easy].
Qed.

Lemma clear p e r u d (pr:D.prime p) (skip:~Nat.divide p r)
    (unit:~Nat.divide p u) (cap:Nat.divide d (p^e*r)) : Nat.gcd d (p+u*r)=1.
Proof.
  set (g:=Nat.gcd d (p+u*r)).
  assert (z:g<>0) by (unfold g;intro E;apply Nat.gcd_eq_0 in E;pose proof (proj1 pr);lia).
  destruct (Nat.eq_dec g 1);[easy|].
  destruct (D.prime_factor g ltac:(lia)) as [q [pq dvd]].
  assert (Q:Nat.divide q (p^e*r)) by (apply (Nat.divide_trans _ _ _ dvd);
    apply Nat.divide_trans with d;[apply Nat.gcd_divide_l|easy]).
  assert (K:Nat.divide q (p+u*r)) by (apply (Nat.divide_trans _ _ _ dvd);apply Nat.gcd_divide_r).
  assert (eq:q=p).
  { assert (B:Nat.divide q p).
    { destruct (D.splitPrime _ _ _ pq Q) as [a|a].
      - exact (D.primePower q p e pq a).
      - replace p with (p+u*r-u*r) by lia. apply Nat.divide_sub_r;[easy|apply Nat.divide_mul_r;easy]. }
    destruct (proj2 pr _ B) as [A|A];[pose proof (proj1 pq);lia|easy]. }
  subst q. pose proof (Nat.divide_add_cancel_r p p (u*r) (Nat.divide_refl p) K) as H.
  destruct (D.splitPrime _ _ _ pr H);easy.
Qed.

Lemma collision m x p h (large:32<m) (low:0<x) (prime:D.prime p)
    (a:original x) (b:original (x*p)) (div:Nat.divide x m) (absent:~Nat.divide (x*p) m) :
    exists y,observed m x /\ observed m y /\ x mod m=x /\ y mod m=x*p /\
      forall d,d<=h -> (Nat.divide d x <-> Nat.divide d y).
Proof.
  destruct div as [u U].
  assert (unit:~Nat.divide p u) by (intros [z E];apply absent;exists z;nia).
  destruct (peel p _ prime (positive h)) as [e [r [H odd]]].
  set (y:=x*(p+u*r)).
  assert (A:x mod m=x) by (apply Nat.mod_small;unfold original in a;lia).
  assert (B:y mod m=x*p).
  { replace y with (x*p+r*m) by (unfold y;nia). rewrite Nat.Div0.mod_add.
    apply Nat.mod_small;unfold original in b;lia. }
  exists y;split;[apply visible;[easy|rewrite A;easy]|].
  split;[apply visible;[easy|rewrite B;easy]|]. split;[easy|split;[easy|]].
  intros d bound;split;[intro h0;apply Nat.divide_mul_l;easy|].
  intro pass. destruct (Nat.eq_dec d 0) as [->|pos].
  - destruct pass as [t v]. pose proof (proj1 prime). unfold y in v;nia.
  - apply (Nat.gauss d (p+u*r) x);[rewrite Nat.mul_comm;exact pass|].
    apply (clear p e r u d prime odd unit). rewrite <-H;apply includes;lia.
Qed.

Lemma edge m h p x (large:32<m) (rule:resolves m h) (low:0<x) (pr:D.prime p)
    (a:original x) (b:original (x*p)) (div:Nat.divide x m) : Nat.divide (x*p) m.
Proof.
  destruct (Nat.eq_dec (m mod (x*p)) 0) as [E|E];[apply Nat.Lcm0.mod_divide;easy|].
  assert (A:~Nat.divide (x*p) m) by (rewrite <-Nat.Lcm0.mod_divide;easy).
  destruct (collision m x p h large low pr a b div A) as [y [c [d [X [Y S]]]]].
  specialize (rule _ _ c d S);pose proof (proj1 pr);nia.
Qed.

Definition eleven := [2;3;4;5;7;8;9;11;13;16;32].
Definition basis : Z := 1441440%Z.
Definition baseDiv m := (basis | Z.of_nat m)%Z.
Definition certified_by m := forall p,In p eleven -> Nat.divide p m.
Fixpoint join (xs:list nat) := match xs with
 | []=>1%Z | p::rest=>Z.lcm (Z.of_nat p) (join rest) end.
Lemma price : join eleven=basis.
Proof. vm_compute;reflexivity. Qed.
Lemma combine xs z : (join xs|z)%Z <-> forall p,In p xs -> (Z.of_nat p|z)%Z.
Proof.
  induction xs as [|p xs IH].
  - split;[intros h a m;easy|intros;cbn [join];apply Z.divide_1_l].
  - cbn [join]. split.
    + intros h a [<-|m].
      * exact (Z.divide_trans _ _ _ (Z.divide_lcm_l _ _) h).
      * apply (proj1 IH (Z.divide_trans _ _ _ (Z.divide_lcm_r _ _) h) a m).
    + intro f;apply Z.lcm_least;[apply f;left;easy|apply IH;intros;apply f;right;easy].
Qed.
Lemma all_tests m : baseDiv m <-> certified_by m.
Proof.
  unfold baseDiv,certified_by;rewrite <-price,combine.
  split;intros h p y;specialize (h _ y);apply cast_div;easy.
Qed.

Lemma test_small p : (1 <? p) && forallb (fun d => negb (p mod d =? 0)) (seq 2 (p-2)) = true ->
    D.prime p.
Proof.
  rewrite Bool.andb_true_iff,Nat.ltb_lt,forallb_forall.
  intros [a h]. split;[easy|]. intros d u.
  destruct (Nat.eq_dec d 1);[auto|]. destruct (Nat.eq_dec d p);[auto|].
  pose proof (Nat.divide_pos_le d p ltac:(lia) u).
  assert (d<>0) by (destruct u;nia).
  specialize (h d ltac:(apply in_seq;lia)).
  rewrite Bool.negb_true_iff,Nat.eqb_neq in h.
  apply Nat.Lcm0.mod_divide in u;easy.
Qed.

Theorem necessary m h (large:32<m) (H:resolves m h) : baseDiv m.
Proof.
  assert (first:forall p, p<=16 -> D.prime p -> Nat.divide p m).
  { intros p k pr;replace p with (1*p) by lia;apply (edge m h p 1 large H);[lia|easy|unfold original;lia|
      unfold original;lia|apply Nat.divide_1_l]. }
  pose proof (first 2 ltac:(lia) D.prime2) as two.
  pose proof (first 3 ltac:(lia) D.prime3) as three.
  assert (four:Nat.divide 4 m) by (apply (edge m h 2 2 large H);try exact D.prime2;auto;unfold original;lia).
  assert (eight:Nat.divide 8 m) by (apply (edge m h 2 4 large H);try exact D.prime2;auto;unfold original;lia).
  assert (sixteen:Nat.divide 16 m) by (apply (edge m h 2 8 large H);try exact D.prime2;auto;unfold original;lia).
  assert (thirtytwo:Nat.divide 32 m) by (apply (edge m h 2 16 large H);try exact D.prime2;auto;unfold original;lia).
  assert (nine:Nat.divide 9 m) by (apply (edge m h 3 3 large H);try exact D.prime3;auto;unfold original;lia).
  apply all_tests. intros d mem. cbn [eleven In] in mem.
  repeat destruct mem as [<-|mem];try assumption;try contradiction.
  all: apply first;[lia|apply test_small;vm_compute;reflexivity].
Qed.
