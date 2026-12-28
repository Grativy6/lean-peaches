(* A descent using the odd representative of a square root of two.
   The smaller positive factor satisfies the very same hypothesis. *)
From Stdlib Require Import ZArith Arith Lia.
Local Open Scope Z_scope.

Definition sign d := d mod 8=1 \/ d mod 8=7.

Lemma odd_square x (h:x mod 2=1) : (x*x-2) mod 8=7.
Proof.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 8 ltac:(lia)).
  pose proof (Z.div_mod x 8 ltac:(lia)).
  rewrite Zminus_mod,Zmult_mod.
  assert (x mod 8=1 \/ x mod 8=3 \/ x mod 8=5 \/ x mod 8=7) by lia.
  destruct H2 as [e|[e|[e|e]]];rewrite e;reflexivity.
Qed.

Lemma other_factor d v (s:sign v) (both:(v*d) mod 8=7) : sign d.
Proof.
  rewrite Zmult_mod in both. destruct s as [one|seven].
  - rewrite one,Z.mul_1_l,Z.mod_mod in both by lia;right;exact both.
  - rewrite seven in both. pose proof (Z.mod_pos_bound d 8 ltac:(lia)).
    pose proof (Z.div_mod (7*(d mod 8)) 8 ltac:(lia)).
    left;lia.
Qed.

Lemma odd_root d a (big:2<d) (par:d mod 2=1) (root:(d|a*a-2)) :
   exists y,0<=y<=d /\ y mod 2=1 /\ (d|y*y-2).
Proof.
  set (r:=a mod d).
  assert (range:0<=r<d) by (apply Z.mod_pos_bound;lia).
  assert (same:(d|r*r-2)).
  { replace (r*r-2) with (a*a-2+(r-a)*(r+a)) by ring.
    apply Z.divide_add_r;[exact root|apply Z.divide_mul_l].
    unfold r;rewrite Z.mod_eq by lia. exists (-(a/d));ring. }
  destruct (Z.eq_dec (r mod 2) 1) as [e|e].
  - exists r;split;[lia|tauto].
  - exists (d-r);split;[lia|split].
    + pose proof (Z.mod_pos_bound r 2 ltac:(lia)).
      assert (k:r mod 2=0) by lia. rewrite Zminus_mod,par,k;reflexivity.
    + replace ((d-r)*(d-r)-2) with (r*r-2+d*(d-2*r)) by ring.
      apply Z.divide_add_r;[exact same|apply Z.divide_factor_l].
Qed.

Theorem descend d a (positive:0<d) (par:d mod 2=1) (root:(d|a*a-2)) : sign d.
Proof.
  assert (bound:exists k:nat,d<=Z.of_nat k) by (exists (Z.to_nat d);lia).
  destruct bound as [k h].
  revert d a positive par root h. induction k as [|k ih];intros d a pos par root h;[lia|].
  destruct (Z.le_gt_cases d 2) as [small|big].
  - assert (d=1) by (pose proof (Z.div_mod d 2 ltac:(lia));lia);subst;left;reflexivity.
  - destruct (odd_root d a ltac:(lia) par root) as [y [range [oy [v eq]]]].
    assert (y<>1) by (intro e;subst y;destruct (Z_le_gt_dec v (-1));nia).
    pose proof (Z.div_mod y 2 ltac:(lia)).
    assert (2<y) by lia.
    assert (sm:0<v<d) by nia.
    assert (ov:v mod 2=1).
    { assert (hodd:(v*d) mod 2=1).
      { rewrite <-eq,Zminus_mod,Zmult_mod,oy;reflexivity. }
      rewrite Zmult_mod,par,Z.mul_1_r,Z.mod_mod in hodd by lia;exact hodd. }
    apply (other_factor d v).
    + apply (ih v y);[lia|exact ov|exists d;nia|lia].
    + rewrite <-eq;exact (odd_square y oy).
Qed.

Lemma lifted_two d w (pos:0<d) (odd:d mod 2=1) (wp:0<w) (wo:w mod 2=1)
    (div:(d|2^w-1)) : sign d.
Proof.
  set (t:=(w+1)/2). assert (tw:t+t=w+1).
  { unfold t;pose proof (Z.div_mod w 2 ltac:(lia)).
    pose proof (Z.div_mod (w+1) 2 ltac:(lia));pose proof (Z.mod_pos_bound (w+1) 2 ltac:(lia));lia. }
  apply (descend d (2^t) pos odd).
  rewrite <-Z.pow_add_r,tw,Z.pow_add_r by lia.
  replace (2^w*2^1-2) with ((2^w-1)*2) by ring. now apply Z.divide_mul_l.
Qed.

Lemma add_seven d w (pos:0<d) (odd:d mod 2=1) (wp:0<w) (wo:w mod 2=1)
    (div:(d|7*(2^w-1))) : sign d.
Proof.
  destruct (Z.eq_dec (d mod 7) 0) as [e|e].
  - apply Z.mod_divide in e;[|lia]. destruct e as [k eq].
    rewrite eq,Z.mul_comm in div.
    apply Z.mul_divide_cancel_l in div;[|lia].
    assert (ok:k mod 2=1).
    { rewrite eq,Zmult_mod in odd.
      change ((k mod 2*1) mod 2=1) in odd;rewrite Z.mul_1_r,Z.mod_mod in odd by lia;exact odd. }
    destruct (lifted_two k w ltac:(lia) ok wp wo div) as [h|h];unfold sign;
      rewrite eq,Zmult_mod,h;[right|left];reflexivity.
  - assert (g:Z.gcd d 7=1).
    { rewrite <- Z.gcd_comm,<- Z.gcd_mod by lia.
      pose proof (Z.mod_pos_bound d 7 ltac:(lia)).
      assert (d mod 7=1 \/ d mod 7=2 \/ d mod 7=3 \/ d mod 7=4 \/ d mod 7=5 \/ d mod 7=6)
        as [h|[h|[h|[h|[h|h]]]]] by lia;rewrite h;reflexivity. }
    exact (lifted_two d w pos odd wp wo (Z.gauss d _ _ div g)).
Qed.

Lemma cancel_two d t p (odd:d mod 2=1) (pos:0<=t) (v:(d|2^t*p)) : (d|p).
Proof.
  replace t with (Z.of_nat (Z.to_nat t)) in v by lia.
  revert v. generalize (Z.to_nat t). intro u;induction u as [|u h];intro dv.
  - now rewrite Nat2Z.inj_0,Z.pow_0_r,Z.mul_1_l in dv.
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in dv by lia.
    apply h. apply (Z.gauss d 2 _ dv). rewrite Z.gcd_comm,<- Z.gcd_mod by lia.
    rewrite odd;reflexivity.
Qed.

Lemma remove_gcd m q b (pos:0<m) (div:(m|b*q)) : (m/Z.gcd m b|q).
Proof.
  set (g:=Z.gcd m b).
  assert (nz:g<>0) by (unfold g;intro h;apply Z.gcd_eq_0 in h;lia).
  assert (l:m=g*(m/g)) by (apply Z.div_exact;[lia|apply Z.mod_divide;[lia|apply Z.gcd_divide_l]]).
  assert (r:b=g*(b/g)) by (apply Z.div_exact;[lia|apply Z.mod_divide;[lia|apply Z.gcd_divide_r]]).
  apply (Z.gauss _ (b/g));[|now apply Z.gcd_div_gcd].
  apply (proj1 (Z.mul_divide_cancel_l _ _ g nz)). rewrite <-l,Z.mul_assoc,<-r;exact div.
Qed.

Definition lit d := ((d mod 8 =? 3) || (d mod 8 =? 5))%bool.
Lemma emit u g (odd:u mod 2=1) (oddg:g mod 2=1) (dv:(g|u)) (ng:g<>0)
   (s:sign (u/g)) : lit u=lit g.
Proof.
  assert (e:u=u/g*g) by (rewrite Z.mul_comm;apply Z.div_exact;[exact ng|apply Z.mod_divide;auto]).
  unfold lit. rewrite e at 1 2. rewrite Zmult_mod.
  assert (g mod 8=1 \/ g mod 8=3 \/ g mod 8=5 \/ g mod 8=7).
  { pose proof (Z.mod_pos_bound g 8 ltac:(lia)).
    pose proof (Z.div_mod g 8 ltac:(lia));pose proof (Z.div_mod g 2 ltac:(lia));lia. }
  destruct s as [x|x];destruct H as [y|[y|[y|y]]];rewrite x,y;reflexivity.
Qed.

Lemma odd_factor g p (h:(g|p)) (odd:p mod 2=1) : g mod 2=1.
Proof.
  destruct h as [v ->]. rewrite Zmult_mod in odd.
  pose proof (Z.mod_pos_bound g 2 ltac:(lia)).
  destruct (Z.eq_dec (g mod 2) 0) as [e|e];[rewrite e,Z.mul_0_r in odd;discriminate|lia].
Qed.

Lemma lamp m k u t w (pos:0<m) (kp:0<=k) (ku:m=2^k*u) (odd:u mod 2=1)
    (tp:0<=t) (wp:0<w) (wo:w mod 2=1)
    (div:(m|2^t*(6435*(7*(2^w-1))))) : lit u=lit (Z.gcd m 6435).
Proof.
  set (g:=Z.gcd m 6435).
  assert (pg:0<g).
  { pose proof (Z.gcd_nonneg m 6435). unfold g.
    destruct (Z.eq_dec (Z.gcd m 6435) 0) as [e|e];[apply Z.gcd_eq_0 in e|];lia. }
  assert (og:g mod 2=1) by (apply (odd_factor g 6435);[apply Z.gcd_divide_r|reflexivity]).
  assert (gu:(g|u)).
  { apply (cancel_two g k u og kp). rewrite <-ku;apply Z.gcd_divide_l. }
  assert (um:(u|m)) by (rewrite ku;apply Z.divide_factor_r).
  assert (same:g=Z.gcd u 6435).
  { apply Z.divide_antisym_nonneg;[lia|apply Z.gcd_nonneg| |].
    - apply Z.gcd_greatest;[exact gu|apply Z.gcd_divide_r].
    - apply Z.gcd_greatest;[eapply Z.divide_trans;[apply Z.gcd_divide_l|exact um]|apply Z.gcd_divide_r]. }
  assert (pu:0<u) by (pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) kp);nia).
  assert (rebuild:u=g*(u/g)) by (apply Z.div_exact;[lia|apply Z.mod_divide;[lia|assumption]]).
  apply (emit u g odd og gu ltac:(lia)).
  apply (add_seven _ w);[nia|apply (odd_factor (u/g) u);[|exact odd]|exact wp|exact wo|].
  - exists g;exact rebuild.
  - rewrite same. apply (remove_gcd u _ 6435 pu).
    apply (cancel_two u t _ odd tp). exact (Z.divide_trans _ _ _ um div).
Qed.
