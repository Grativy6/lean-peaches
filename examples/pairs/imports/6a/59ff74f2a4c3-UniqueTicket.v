(* At the second-interval boundary the block must be one. A small
   pair of odd offsets cannot both fit the same sample on one side. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia List.
Require Import BlockPacket PacketShape RepeatedBits.
Local Open Scope Z_scope.

Lemma parity n u c (pos:(0<n)%nat) (odd:snd c mod 2=1) (fit:square n 1 u c) :
   fst c mod 2=1 /\ Z.of_nat u mod 2=1.
Proof.
  destruct n;[lia|]. unfold square in fit;rewrite Nat.pow_succ_r',Nat2Z.inj_mul in fit.
  change (Z.of_nat 1) with 1 in fit. change (Z.of_nat 2) with 2 in fit.
  destruct fit as [a eq].
  assert (one:(fst c*Z.of_nat u*Z.of_nat u) mod 2=1).
  { replace (fst c*Z.of_nat u*Z.of_nat u) with (snd c+a*Z.of_nat (2^n)*2) by nia.
    now rewrite Z_mod_plus_full. }
  rewrite Zmult_mod,(Zmult_mod (fst c) (Z.of_nat u)) in one.
  pose proof (Z.mod_pos_bound (fst c) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.of_nat u) 2 ltac:(lia)).
  destruct (Z.eq_dec (fst c mod 2) 0) as [x|x];[rewrite x,Z.mul_0_l in one;discriminate|].
  destruct (Z.eq_dec (Z.of_nat u mod 2) 0) as [y|y];[rewrite y,Z.mul_0_r in one;discriminate|lia].
Qed.

Lemma half_cancel x y n (odd:x mod 4=2) (v:(Z.of_nat (2^(S n)) | x*y)) :
    (Z.of_nat (2^n)|y).
Proof.
  assert (eq:x=2*(2*(x/4)+1)) by (pose proof (Z.div_mod x 4 ltac:(lia));lia).
  assert (q:(2*(x/4)+1) mod 2=1).
  { replace (2*(x/4)+1) with (1+(x/4)*2) by ring. rewrite Z_mod_plus_full;reflexivity. }
  apply (odd_cancel _ _ _ q).
  apply (proj1 (Z.mul_divide_cancel_l _ _ 2 ltac:(lia))).
  rewrite Z.mul_assoc,<-eq.
  rewrite Nat.pow_succ_r',Nat2Z.inj_mul in v;exact v.
Qed.
Lemma close y d (pos:-d<y<d) (dv:(d|y)) : y=0.
Proof.
  destruct (Z.lt_trichotomy y 0) as [h|[h|h]];[|exact h|].
  - pose proof (Z.divide_pos_le d (-y) ltac:(lia) (proj2 (Z.divide_opp_r _ _) dv));lia.
  - pose proof (Z.divide_pos_le d y h dv);lia.
Qed.

Lemma only_one n u v c (pos:(0<n)%nat) (odd:snd c mod 2=1)
    (small:(4*u<2^n)%nat) (tiny:(4*v<2^n)%nat)
    (first:square n 1 u c) (second:square n 1 v c) : u=v.
Proof.
  destruct (parity _ _ _ pos odd first) as [a x].
  pose proof (proj2 (parity _ _ _ pos odd second)) as y.
  assert (dv:(Z.of_nat (2^n) | (Z.of_nat u-Z.of_nat v)*(Z.of_nat u+Z.of_nat v))).
  { apply (odd_cancel _ _ _ a).
    replace (fst c*((Z.of_nat u-Z.of_nat v)*(Z.of_nat u+Z.of_nat v))) with
      ((fst c*Z.of_nat u*Z.of_nat u-snd c*Z.of_nat 1)-
       (fst c*Z.of_nat v*Z.of_nat v-snd c*Z.of_nat 1)) by ring.
    exact (Z.divide_sub_r _ _ _ first second). }
  destruct n;[lia|]. rewrite Nat.pow_succ_r' in small,tiny.
  pose proof (Z.div_mod (Z.of_nat u) 2 ltac:(lia)).
  pose proof (Z.div_mod (Z.of_nat v) 2 ltac:(lia)).
  pose proof (Z.div_mod (Z.of_nat u-Z.of_nat v) 4 ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.of_nat u-Z.of_nat v) 4 ltac:(lia)).
  pose proof (Z.div_mod (Z.of_nat u+Z.of_nat v) 4 ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.of_nat u+Z.of_nat v) 4 ltac:(lia)).
  destruct (Z.eq_dec ((Z.of_nat u+Z.of_nat v) mod 4) 2) as [e|e].
  - rewrite Z.mul_comm in dv.
    pose proof (half_cancel _ _ n e dv) as h.
    pose proof (close (Z.of_nat u-Z.of_nat v) (Z.of_nat (2^n)) ltac:(lia) h);lia.
  - assert (p:(Z.of_nat u-Z.of_nat v) mod 4=2) by lia.
    pose proof (half_cancel _ _ n p dv) as h.
    pose proof (close (Z.of_nat u+Z.of_nat v) (Z.of_nat (2^n)) ltac:(lia) h);lia.
Qed.

Local Open Scope nat_scope.
Definition short c b m t i := exists w u, route c m (Nat.log2 m) b t i w u.

Lemma one_block c m b t i (late:28<=m) (a:short c b m t i) :
    2^Nat.log2 m<=i<2^Nat.log2 m+2^Nat.log2 m.
Proof.
  destruct a as [w [u h]]. unfold route in h;cbv zeta in h.
  pose proof (wide m late).
  assert (pos:0<i) by (destruct i;[change (Nat.log2 0) with 0 in *;lia|lia]).
  pose proof (floor_pow i pos).
  replace (Nat.log2 i) with (Nat.log2 m) in H0 by lia.
  rewrite Nat.add_1_r,Nat.pow_succ_r' in H0;lia.
Qed.

Lemma space s (lo:3<=s) : 2*s+2<=2^s.
Proof. induction lo;[vm_compute;lia|]. rewrite Nat.pow_succ_r';lia. Qed.

Lemma four_short m q t s (late:28<=m) (low:3<=q) (ok:window m q t s) :
    4*(t mod lengthAt m s)<lengthAt m s.
Proof.
  destruct ok as [le [hi [above [pos [left edge]]]]].
  assert (e:2^s<=m) by (destruct (flow m s hi);lia).
  pose proof (space s ltac:(lia)).
  apply Nat.lt_le_trans with (m:=2^2*2^(m+s-2^s)).
  - change (4*(t mod lengthAt m s)<4*2^(m+s-2^s));lia.
  - rewrite <- Nat.pow_add_r. apply grow;lia.
Qed.
Lemma read c b m t i (late:28<=m) (a:short c b m t i) :
    exists u,t=lengthAt m (Nat.log2 i)+u /\ 4*u<lengthAt m (Nat.log2 i) /\
      (snd (c b i) mod 2=1)%Z /\ square (m-Nat.log2 i) 1 u (c b i).
Proof.
  destruct a as [w [u path]];unfold route in path;cbv zeta in path.
  destruct path as [sum [top [l [cap [_ [half [form [win [odd test]]]]]]]]].
  replace (Nat.log2 i-Nat.log2 m+1) with 1 in cap by lia.
  change (w<2) in cap. replace w with 1 in * by lia.
  exists u;split;[now rewrite Nat.mul_1_r in form|].
  pose proof (wide m late). pose proof (four_short _ (Nat.log2 m) _ _ late ltac:(lia) win) as bound.
  rewrite <- (Nat.mod_unique t (lengthAt m (Nat.log2 i)) 1 u ltac:(lia) form) in bound;auto.
Qed.

Lemma same c b m t v i (late:28<=m)
  (a:short c b m t i) (z:short c b m v i) : t=v.
Proof.
  destruct (read _ _ _ _ _ late a) as [x [u [h [o q]]]].
  destruct (read _ _ _ _ _ late z) as [y [f [j [_ k]]]].
  pose proof (one_block _ _ _ _ _ late a) as data.
  assert (le:Nat.log2 i<=Nat.log2 m).
  { apply (proj2 (bounds i (Nat.log2 m) (Nat.log2 m) (proj1 data)
      ltac:(rewrite Nat.add_1_r,Nat.pow_succ_r';lia))). }
  pose proof (wide m late).
  pose proof (only_one (m-Nat.log2 i) x y (c b i) ltac:(lia) o h j q k);lia.
Qed.

Definition failed m q t := 1<=t<=limit m q /\ ~full m t.
Definition count_le m q bound :=
  forall xs, NoDup xs -> (forall t,In t xs -> failed m q t) -> length xs<=bound.

Lemma labels c m (late:28<=m)
   (h:forall b t,b<=1 -> t<=limit m (Nat.log2 m) ->
     exact (row b m t) \/ exists i x u,packet c m (Nat.log2 m) b t i x u)
   t (f:failed m (Nat.log2 m) t) :
    exists b i,b<=1 /\ short c b m t i.
Proof.
  destruct f as [[pos fit] bad].
  assert (z:exists b,b<=1 /\ exists i x u,packet c m (Nat.log2 m) b t i x u).
  { destruct (h 0 t ltac:(lia) fit) as [left|one];[|exists 0;auto].
    destruct (h 1 t ltac:(lia) fit) as [right|two];[|exists 1;auto].
    exfalso;apply bad;now split. }
  destruct z as [b [small [i [x [u p]]]]].
  pose proof (wide m late).
  destruct (unpack c m (Nat.log2 m) b t i x u late ltac:(lia) small fit p) as [w path].
  exists b,i;split;[exact small|now exists w,u].
Qed.

Theorem all_second m (late:28<=m) (src:supplied m (Nat.log2 m)) :
    count_le m (Nat.log2 m) (2^(Nat.log2 m+1)).
Proof.
  destruct src as [c h]. intros xs nd fam.
  set (B:=2^Nat.log2 m).
  assert (place:exists tokens:list nat, NoDup tokens /\ length tokens=length xs /\
     forall z, In z tokens -> exists t b i, In t xs /\ b<=1 /\
       short c b m t i /\ z=b*B+i).
  { induction nd as [|t xs fresh nd ih].
    - exists nil;split;[constructor|split;[reflexivity|intros z e;inversion e]].
    - destruct (ih (fun j mem=>fam j (or_intror mem))) as [ys [uniq [len charge]]].
      destruct (labels _ _ late h t (fam t (or_introl eq_refl))) as [b [i [sb q]]].
      exists (cons (b*B+i) ys);split;[constructor;[|assumption]|].
      + intro paid;destruct (charge _ paid) as [v [d [j [vx [sd [tr eq]]]]]].
        pose proof (one_block _ _ _ _ _ late q) as lo.
        pose proof (one_block _ _ _ _ _ late tr) as hi. fold B in lo,hi.
        assert (b=d /\ i=j) as [-> ->].
        { destruct b as [|[|b]],d as [|[|d]];try lia. }
        exact (fresh (eq_ind_r (fun x=>In x xs) vx (same _ _ _ _ _ _ late q tr))).
      + split;[cbn;lia|]. intros a [<-|m0].
        * exists t,b,i;split;[now left|auto].
        * destruct (charge _ m0) as [v [r [j [v1 rest]]]].
          exists v,r,j;split;[now right|assumption]. }
  destruct place as [ys [uniq [len charge]]].
  assert (inc:incl ys (seq B (2*B))).
  { intros z mem;destruct (charge _ mem) as [v [d [i [_ [sd [q eq]]]]]].
    pose proof (one_block _ _ _ _ _ late q) as lo;fold B in lo.
    apply in_seq;destruct d as [|[|d]];lia. }
  pose proof (NoDup_incl_length uniq inc) as bound;rewrite length_seq in bound.
  rewrite Nat.add_1_r,Nat.pow_succ_r';fold B;lia.
Qed.
