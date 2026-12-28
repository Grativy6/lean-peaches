From Stdlib Require Import Arith ZArith Lia Bool.
Open Scope Z_scope.

Definition g (x:Z) := (x*(x-1))^3+2*x+4.
Definition piece y := y*(2*y-1).
Definition h y := 2*(piece y)^3+y+1.
Definition price i := 2^Z.of_nat i.

Lemma first : price 0=1.
Proof. reflexivity. Qed.
Lemma next n : price (S n)=2*price n.
Proof. unfold price. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma positive n : 0<price n.
Proof. unfold price. apply Z.pow_pos_nonneg;lia. Qed.

Lemma scale y : g (2*y)=4*h y.
Proof. unfold g,h,piece. ring. Qed.
Lemma even_input x (ok:(4|g x)) : exists y,x=2*y.
Proof.
  assert (u:exists r,x*(x-1)=2*r).
  { pose proof (Z.div_mod x 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound x 2 ltac:(lia)).
    destruct (Z.eq_dec (x mod 2) 0).
    - exists (x/2*(x-1)). nia.
    - exists (x*(x/2)). replace (x-1) with (2*(x/2)) by lia. ring. }
  destruct u as [r eq]. destruct ok as [k val].
  unfold g in val. rewrite eq in val.
  replace ((2*r)^3) with (8*r^3) in val by ring.
  exists (k-2*r^3-1). lia.
Qed.

Definition rate x y :=
  (2*(x+y)-1)*(piece x^2+piece x*piece y+piece y^2).
Lemma change_h x y : h x-h y=(x-y)*(1+2*rate x y).
Proof. unfold h,rate,piece. ring. Qed.

Lemma cancel n a b (dv:(price n|a*(1+2*b))) : (price n|a).
Proof.
  induction n as [|n ih];[rewrite first;apply Z.divide_1_l|].
  rewrite next in dv. destruct dv as [t eq].
  assert (u:(price n|a*(1+2*b))) by (exists (2*t);rewrite eq;ring).
  destruct (ih u) as [w h0]. exists (t-w*b). rewrite next. replace ((t-w*b)*(2*price n)) with (t*(2*price n)-(w*price n)*(2*b)) by ring.
  rewrite <-eq,<-h0. ring.
Qed.

Lemma subtract n x y (a:(price n|h x)) (b:(price n|h y)) :
    (price n|x-y).
Proof.
  apply (cancel n _ (rate x y)). rewrite <-change_h. apply Z.divide_sub_r;assumption.
Qed.

Fixpoint chosen (n:nat) : Z :=
  match n with
  | O=>0
  | S t=>let y:=chosen t in y+((h y/price t) mod 2)*price t
  end.

Lemma digit n : 0<=chosen n<price n /\ (price n|h (chosen n)).
Proof.
  induction n as [|n [bound [c eq]]].
  - rewrite first. split;[change (0<=0<1);lia|apply Z.divide_1_l].
  - change (0<=chosen n+(h (chosen n)/price n mod 2)*price n<price (S n) /\
        (price (S n)|h (chosen n+(h (chosen n)/price n mod 2)*price n))).
    pose proof (positive n).
    assert (div:h (chosen n)/price n=c) by (rewrite eq,Z.div_mul by lia;reflexivity).
    rewrite div,next.
    pose proof (Z.div_mod c 2 ltac:(lia)). pose proof (Z.mod_pos_bound c 2 ltac:(lia)).
    split;[nia|].
    set (x:=chosen n+c mod 2*price n).
    pose proof (change_h x (chosen n)).
    exists (c/2 + c mod 2*(1+rate x (chosen n))).
    replace (x-chosen n) with (c mod 2*price n) in * by (unfold x;lia).
    nia.
Qed.

(* Canonical binary root = a compatible sequence of reduced solutions.
   Uniqueness is pointwise, no extensionality axiom. *)
Definition path (z:nat->Z) := forall n,
  0<=z n<price n /\ (price n|g (z n)) /\ (price n|z (S n)-z n).
Definition unique_path :=
   exists z,path z /\ forall w,path w->forall n,w n=z n.
Definition point (n:nat) := match n with O=>0 | S i=>2*chosen i end.

Lemma through : path point.
Proof.
  intros [|i].
  - rewrite first. split;[change (0<=0<1);lia|split;apply Z.divide_1_l].
  - destruct (digit i) as [le [c eq]].
    change (0<=2*chosen i<price (S i) /\ (price (S i)|g (2*chosen i)) /\
      (price (S i)|2*chosen (S i)-2*chosen i)).
    rewrite next,scale. split;[lia|split].
    + exists (2*c). rewrite eq. ring.
    + exists (h (chosen i)/price i mod 2).
      change (2*(chosen i+h (chosen i)/price i mod 2*price i)-2*chosen i=
        h (chosen i)/price i mod 2*(2*price i)). ring.
Qed.

Lemma equal_digit n a b (i:0<=a<price n) (j:0<=b<price n) (d:(price n|a-b)) : a=b.
Proof.
  destruct d as [x eq]. destruct (Z.lt_trichotomy x 0) as [lt|[z|gt]];nia.
Qed.

Theorem unique : unique_path.
Proof.
  exists point. split;[apply through|].
  intros w h0 [|n].
  - pose proof (proj1 (h0 O)). rewrite first in *. change (w O=0). lia.
  - destruct (h0 (S n)) as [bound [_ link]].
    destruct (proj1 (proj2 (h0 (S (S n))))) as [r paid].
    rewrite !next in paid.
    assert (even:(4|g (w (S (S n))))) by (exists (r*price n);rewrite paid;ring).
    destruct (even_input _ even) as [v ev]. rewrite ev,scale in paid.
    assert (strong:(price n|h v)) by (exists r;nia).
    destruct (subtract _ _ _ strong (proj2 (digit n))) as [t eq].
    apply (equal_digit _ _ _ bound (proj1 (through (S n)))).
    destruct link as [b close]. rewrite ev in close.
    change (price (S n)|w (S n)-2*chosen n).
    exists (t-b). rewrite next in *. nia.
Qed.
