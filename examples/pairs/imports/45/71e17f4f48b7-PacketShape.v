From Stdlib Require Import Arith PeanoNat ZArith Lia List Bool.
Require Import BlockPacket.
Local Open Scope Z_scope.

Lemma odd_cancel a n c (odd:a mod 2=1) (dv:(Z.of_nat (2^n)|a*c)) :
    (Z.of_nat (2^n)|c).
Proof.
  pose proof (Z.div_mod a 2 ltac:(lia)).
  assert (twice:2*(a/2)+1=a) by lia.
  revert c dv. induction n as [|n ih];intros c dv.
  - apply Z.divide_1_l.
  - rewrite Nat.pow_succ_r',Nat2Z.inj_mul in dv|-*.
    change (Z.of_nat 2) with 2 in *.
    destruct dv as [d e].
    assert (mid:(2|c)).
    { exists (d*Z.of_nat (2^n)-(a/2)*c);nia. }
    destruct mid as [r er].
    assert (small:(Z.of_nat (2^n)|a*r)) by (exists d;nia).
    destruct (ih r small) as [s v];exists s;nia.
Qed.

Lemma cast a b : (Z.of_nat a|Z.of_nat b) <-> Nat.divide a b.
Proof.
  split.
  - intros [x eq]. destruct (Nat.eq_dec a 0) as [->|nz].
    + exists O;lia.
    + assert (0<=x) by nia. exists (Z.to_nat x).
      apply Nat2Z.inj;rewrite Nat2Z.inj_mul,Z2Nat.id by lia;exact eq.
  - intros [x ->];exists (Z.of_nat x);now rewrite Nat2Z.inj_mul.
Qed.
Local Open Scope nat_scope.

Definition square d n u (c:Z*Z) :=
  (Z.of_nat (2^d) | fst c*Z.of_nat u*Z.of_nat u-snd c*Z.of_nat n)%Z.

Lemma extract_block m s t u c (less:u<t) (obs:quadratic (lengthAt m s) t u c) :
    exists w,0<w /\ t=lengthAt m s*w+u /\ square (m-s) w u c.
Proof.
  destruct obs as [odd proof].
  set (B:=lengthAt m s) in *.
  assert (hi:0<B) by apply positive.
  assert (part:Nat.divide B (t-u)).
  { apply cast. unfold B,lengthAt. rewrite Nat2Z.inj_sub by lia.
    apply (odd_cancel (snd c) _ _ odd).
    fold (lengthAt m s);fold B.
    set (l:=(Z.of_nat B*fst c*Z.of_nat u*Z.of_nat u)%Z) in *.
    replace (snd c*(Z.of_nat t-Z.of_nat u))%Z with
       (l-(l-snd c*(Z.of_nat t-Z.of_nat u)))%Z by ring.
    apply Z.divide_sub_r;[unfold l;rewrite <-!Z.mul_assoc;apply Z.divide_factor_l|].
    eapply Z.divide_trans;[apply Z.divide_factor_l|exact proof]. }
  destruct part as [w eq];exists w.
  assert (form:t=B*w+u) by nia.
  split;[nia|split;[exact form|]].
  unfold square;fold (lengthAt m s);fold B.
  apply (proj1 (Z.mul_divide_cancel_l _ _ (Z.of_nat B) ltac:(lia))).
  rewrite form,Nat2Z.inj_add,Nat2Z.inj_mul in proof.
  destruct proof as [z h];exists z.
  rewrite <-h;ring.
Qed.

Lemma ratio i (start:4<=i) : 3*(i+1)<2^i.
Proof. induction start;[vm_compute;lia|]. rewrite Nat.pow_succ_r';lia. Qed.

Lemma fraction b i t x u (start:4<=i) (small:b<=1) (lt:x<t) (eq:(1+b*i)*x=2^i*u)
    (pos:0<u) : 3*u<t.
Proof.
  pose proof (ratio i start).
  assert (hx:(1+b*i)*x<=(1+i)*x) by nia.
  pose proof (proj1 (Nat.mul_lt_mono_pos_r u _ _ pos) H).
  pose proof (proj1 (Nat.mul_lt_mono_pos_l (1+i) _ _ ltac:(lia)) lt).
  nia.
Qed.
Lemma cap m q t s u w (lo:q<=s) (hi:s<=m) (fit:t<=limit m q) (plus:0<u)
    (eq:t=lengthAt m s*w+u) : w<2^(s-q+1).
Proof.
  rewrite (blocks _ s _ lo hi) in fit. destruct (le_lt_dec (2^(s-q+1)) w) as [v|v];[|assumption].
  pose proof (Nat.mul_le_mono_l _ _ (lengthAt m s) v);lia.
Qed.
Lemma half m q (early:2<=q) (le:q<=m) : limit m q<=2^(m-1).
Proof. apply grow;lia. Qed.
Lemma margin m q s i b x u t (early:2<=q) (lo:q<=s) (hi:s<=Nat.log2 m)
    (late:28<=m) (low:2^s<=i) (top:i<2^(s+1)) (small:b<=1) (lt:x<t) (fit:t<=limit m q)
    (eq:(1+b*i)*x=2^i*u) : u<2^(m+s-2^s).
Proof.
  assert (room:2^s<=m) by (destruct (flow m s hi);lia).
  assert (qt:q<=m) by (pose proof (wide m late);lia).
  apply Nat.mul_lt_mono_pos_l with (p:=2^(2^s));[apply positive|].
  rewrite <-Nat.pow_add_r.
  replace (2^s+(m+s-2^s)) with (s+1+(m-1)) by lia.
  rewrite Nat.pow_add_r.
  eapply Nat.le_lt_trans;[exact (Nat.mul_le_mono_r _ _ u (grow _ _ low))|].
  assert (bound:1+b*i<=2^(s+1)) by nia.
  assert (n:x<2^(m-1)) by (pose proof (half m q early qt);lia).
  rewrite <-eq.
  exact (Nat.le_lt_trans _ _ _ (Nat.mul_le_mono_r _ _ x bound)
    (proj1 (Nat.mul_lt_mono_pos_l (2^(s+1)) _ _ (positive _)) n)).
Qed.
Lemma stay m q t s u w (early:2<=q) (lo:q<=s) (hi:s<=Nat.log2 m)
    (late:28<=m) (cut:t=lengthAt m s*w+u) (nw:0<w)
    (fit:t<=limit m q) (price:3*u<t) (edge:u<2^(m+s-2^s)) : 2*u<lengthAt m s.
Proof.
  pose proof (wide m late).
  destruct (Nat.eq_dec s 2) as [e|ne].
  - subst s. assert (q=2) by lia. subst q.
    rewrite (blocks m 2 2 ltac:(lia) ltac:(lia)) in fit. change (t<=lengthAt m 2*2) in fit.
    pose proof (positive (m-2));unfold lengthAt in *.
    destruct (Nat.eq_dec w 1);nia.
  - assert (e:2*s+1<=2^s).
    { assert (3<=s) by lia. clear - H0.
      induction H0;[vm_compute;lia|]. rewrite Nat.pow_succ_r';lia. }
    apply Nat.lt_le_trans with (m:=2*2^(m+s-2^s));[lia|].
    rewrite <- Nat.pow_succ_r'. apply grow;lia.
Qed.

Definition route (c:coefficient) m q b t i w u :=
    let s:=Nat.log2 i in
    q<=s /\ s<=Nat.log2 m /\ 0<w /\ w<2^(s-q+1) /\ 0<u /\
    2*u<lengthAt m s /\ t=lengthAt m s*w+u /\
    window m q t s /\ (snd (c b i) mod 2=1)%Z /\ square (m-s) w u (c b i).

Theorem unpack c m q b t i x u (late:28<=m) (early:2<=q)
   (small:b<=1) (fit:t<=limit m q) (h:packet c m q b t i x u) :
    exists w,route c m q b t i w u.
Proof.
  destruct h as [start [stop [pu [px [lt [eq read]]]]]].
  destruct (bounds _ _ _ start stop) as [qs sp]. set (s:=Nat.log2 i) in *.
  pose proof (wide m late).
  assert (four:4<=i) by (pose proof (grow 2 q early);change (2^2) with 4 in *;lia).
  pose proof (fraction b i t x u four small lt eq pu) as cheap.
  destruct (extract_block m s t u _ ltac:(lia) read) as [w [pw [form sq]]].
  pose proof (cap m q t s u w qs ltac:(lia) fit pu form) as bound.
  destruct (floor_pow i ltac:(lia)) as [l r];fold s in l,r.
  pose proof (margin m q s i b x u t early qs sp late l r small lt fit eq) as edge.
  pose proof (stay m q t s u w early qs sp late form pw fit cheap edge) as left.
  assert (modu:t mod lengthAt m s=u) by (symmetry;exact (Nat.mod_unique t (lengthAt m s) w u ltac:(lia) form)).
  assert (above:lengthAt m s<t) by nia.
  exists w;unfold route;fold s. unfold window;rewrite modu;pose proof (proj1 read);tauto.
Qed.

Lemma first c m q b t i w u (path:route c m q b t i w u) :
   lengthAt m (Nat.log2 m)<t.
Proof.
  unfold route in path;destruct path as [_ [hi [_ [_ [_ [_ [_ [win _]]]]]]]].
  destruct win as [_ [_ [lo _]]].
  eapply Nat.le_lt_trans;[|exact lo];apply grow;lia.
Qed.

Theorem both m t (late:28<=m) (supply:supplied m (Nat.log2 m))
    (hit:t<=lengthAt m (Nat.log2 m)) : full m t.
Proof.
  destruct supply as [c all].
  destruct (wide m late) as [lo hi].
  assert (fit:t<=limit m (Nat.log2 m)) by (eapply Nat.le_trans;[exact hit|apply grow;lia]).
  assert (side:forall b,b<=1 -> exact (row b m t)).
  { intros b small. destruct (all b t small fit) as [done|[i [x [u h]]]];[exact done|].
    destruct (unpack c m (Nat.log2 m) b t i x u late ltac:(lia) small fit h) as [w path].
    pose proof (first _ _ _ _ _ _ _ _ path);lia. }
  split;apply side;lia.
Qed.
