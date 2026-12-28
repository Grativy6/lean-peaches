(* Count distinct remainders, rather than attributing a new offset
   to every passing split. The construction below attains the threshold. *)
From Stdlib Require Import Arith ZArith PeanoNat Lia.
Require Import BlockPacket PacketShape RepeatedBits.
Local Open Scope nat_scope.

Definition span m r s := 2^(m-s+2*r).
Definition off m t s := t mod lengthAt m s.
Definition spacing r s z := s+2+2*r<=z /\ 2^s+2*r<z+s.
Definition joint m q r t s z :=
  t<=limit m q /\ Nat.divide (2^r) t /\ s<z /\
  test m q r t s /\ test m q r t z /\ off m t s<>off m t z.

Lemma taller m r s : span m r s=lengthAt m s*2^(2*r).
Proof. apply Nat.pow_add_r. Qed.
Lemma align m q r t s (h:test m q r t s) :
    exists b,0<b /\ t=off m t s+b*span m r s.
Proof.
  destruct h as [[_ [_ [gt _]]] [_ [b eq]]].
  assert (p:0<lengthAt m s) by apply positive.
  pose proof (Nat.div_mod t (lengthAt m s) ltac:(lia)).
  pose proof (Nat.mod_upper_bound t (lengthAt m s) ltac:(lia)).
  exists b;unfold off;rewrite taller;rewrite eq in H;split;[destruct b;[nia|lia]|nia].
Qed.
Theorem start_at m q r t s (h:test m q r t s) : span m r (Nat.log2 m)<t.
Proof.
  destruct (align _ _ _ _ _ h) as [b [nz form]].
  destruct h as [[_ [le [_ [pos _]]]] _].
  fold (off m t s) in pos.
  pose proof (grow (m-Nat.log2 m+2*r) (m-s+2*r) ltac:(lia)).
  unfold span in *;nia.
Qed.

Theorem longer m q t r (late:28<=m) (lo:2<=q) (hi:q<=Nat.log2 m)
    (fit:t<=limit m q) (bits:Nat.divide (2^r) t) (supply:supplied m q)
    (bound:t<=span m r (Nat.log2 m)) : full m t.
Proof.
  destruct supply as [c all].
  assert (side:forall b,b<=1 -> exact (row b m t)).
  { intros b sb. destruct (all b t sb fit) as [yes|[i [x [u h]]]];[exact yes|].
    destruct (unpack c m q b t i x u late lo sb fit h) as [w path].
    unfold route in path;cbv zeta in path.
    destruct path as [a [z [l [cap [pu [twice [form [win [odd eq]]]]]]]]].
    assert (safe:test m q r t (Nat.log2 i)).
    { split;[exact win|]. rewrite <- (Nat.div_unique t (lengthAt m (Nat.log2 i)) w u ltac:(lia) form).
      exact (price m q t _ u w _ late lo a z odd form eq l cap r bits). }
    pose proof (start_at _ _ _ _ _ safe);lia. }
  split;apply side;lia.
Qed.
Lemma off_bound m q r t s (h:test m q r t s) : off m t s<span m r s.
Proof.
  destruct h as [[_ [_ [_ [_ [small _]]]]] _].
  unfold off,span,lengthAt in *.
  pose proof (grow (m-s) (m-s+2*r) ltac:(lia));lia.
Qed.

Lemma jump m q r t s z (a:test m q r t s) (b:test m q r t z)
    (le:s<z) (ne:off m t s<>off m t z) : span m r z<=off m t s.
Proof.
  destruct (le_lt_dec (span m r z) (off m t s));[assumption|exfalso].
  destruct (align _ _ _ _ _ a) as [u [_ e]],(align _ _ _ _ _ b) as [v [_ f]].
  assert (part:Nat.divide (span m r z) (span m r s)).
  { unfold span;replace (m-s+2*r) with ((m-s+2*r-(m-z+2*r))+(m-z+2*r)) by lia.
    rewrite (Nat.pow_add_r 2 (m-s+2*r-(m-z+2*r)) (m-z+2*r));apply Nat.divide_factor_r. }
  destruct part as [k eq]. rewrite eq, Nat.mul_assoc in e.
  pose proof (off_bound _ _ _ _ _ b).
  apply ne. transitivity (t mod span m r z).
  - rewrite e at 2. rewrite Nat.Div0.mod_add;now rewrite (Nat.mod_small (off m t s) (span m r z)) by assumption.
  - rewrite f at 1. rewrite Nat.Div0.mod_add;now rewrite (Nat.mod_small (off m t z) (span m r z)) by assumption.
Qed.

Theorem apart m q r t s z (late:28<=m) (h:joint m q r t s z) :
   q+2*r<=s /\ spacing r s z /\ z<=Nat.log2 m.
Proof.
  destruct h as [_ [_ [le [a [b ne]]]]].
  pose proof (jump _ _ _ _ _ _ a b le ne) as high.
  destruct a as [[_ [s1 [_ [_ [left right]]]]] [low _]],b as [[_ [z1 _]] _].
  unfold span,off in high. unfold lengthAt in *.
  pose proof (wide m late).
  assert (price:2^(m-z+2*r+1)<2^(m-s)) by (rewrite Nat.add_1_r,Nat.pow_succ_r';lia).
  pose proof (from_power _ _ price).
  pose proof (from_power (m-z+2*r) (m+s-2^s) ltac:(lia)).
  unfold spacing;lia.
Qed.

Definition build m r s z := span m r s+span m r z+2^r.
Lemma window_part m q t r s v b (qs:q+2*r<=s) (hi:s<=Nat.log2 m)
    (eq:t=lengthAt m s*b+v) (pos:0<b) (part:Nat.divide (2^(2*r)) b)
    (bits:0<v) (low:2*v<lengthAt m s) (short:v<2^(m+s-2^s)) :
    test m q r t s /\ off m t s=v.
Proof.
  pose proof (Nat.mod_unique t (lengthAt m s) b v ltac:(lia) eq) as r0.
  pose proof (Nat.div_unique t (lengthAt m s) b v ltac:(lia) eq) as w.
  assert (live:lengthAt m s<t) by nia.
  unfold test,window,off. rewrite <-r0,<-w;repeat split;try assumption;lia.
Qed.
Lemma rise m r s z (sz:s<=z) (hi:z<=m) : span m r s=span m r z*2^(z-s).
Proof. unfold span. rewrite <-Nat.pow_add_r. f_equal;lia. Qed.

Theorem make m q r s z (late:28<=m) (lo:2<=q) (low:q+2*r<=s)
    (gap:spacing r s z) (high:z<=Nat.log2 m) :
    joint m q r (build m r s z) s z.
Proof.
  pose proof (wide m late). destruct gap as [g1 g2].
  assert (lv:0<2^r) by apply positive.
  assert (small:2^(r+1)<lengthAt m z).
  { apply Nat.pow_lt_mono_r_iff;lia. }
  rewrite Nat.add_1_r,Nat.pow_succ_r' in small.
  assert (b:2^r<2^(m+z-2^z)).
  { pose proof (flow _ _ high). apply Nat.pow_lt_mono_r_iff;lia. }
  assert (p:2^(m-z+2*r+2)<=lengthAt m s) by (apply grow;lia).
  assert (large:2^(m-z+2*r+1)<=2^(m+s-2^s)) by (apply grow;lia).
  assert (fit:span m r s<=2^(m-q)) by (apply grow;lia).
  assert (lo1:lengthAt m s<=span m r s) by (apply grow;lia).
  assert (lo2:lengthAt m z<=span m r z) by (apply grow;lia).
  rewrite (Nat.pow_add_r 2 (m-z+2*r) 2) in p.
  rewrite (Nat.pow_add_r 2 (m-z+2*r) 1) in large.
  change (span m r z*4<=lengthAt m s) in p.
  change (span m r z*2<=2^(m+s-2^s)) in large.
  set (T:=build m r s z).
  assert (first:T=lengthAt m s*2^(2*r)+(span m r z+2^r)).
  { unfold T,build;rewrite <-taller;lia. }
  assert (second:T=lengthAt m z*(2^(2*r)*(2^(z-s)+1))+2^r).
  { unfold T,build;rewrite (rise m r s z ltac:(lia) ltac:(lia)),taller;ring. }
  assert (pos:0<2^(2*r)) by apply positive.
  destruct (window_part m q T r s _ _ low ltac:(lia) first pos
    (Nat.divide_refl _) ltac:(lia) ltac:(lia) ltac:(lia)) as [a e].
  destruct (window_part m q T r z (2^r) _ ltac:(lia) high second
     ltac:(nia) (Nat.divide_factor_l _ _) lv small b) as [c f].
  split.
  - unfold limit;rewrite Nat.add_1_r,Nat.pow_succ_r'. unfold T,build;lia.
  - split.
    + rewrite second. apply Nat.divide_add_r;[|apply Nat.divide_refl].
      apply Nat.divide_mul_r,Nat.divide_mul_l.
      replace (2*r) with (r+r) by lia;rewrite Nat.pow_add_r;apply Nat.divide_factor_l.
    + split;[lia|split;[exact a|split;[exact c|rewrite e,f;lia]]].
Qed.

Theorem sharp m q r s z (late:28<=m) (lo:2<=q) :
   (exists t,joint m q r t s z) <-> q+2*r<=s /\ spacing r s z /\ z<=Nat.log2 m.
Proof.
  split.
  - intros [t h];exact (apart _ _ _ _ _ _ late h).
  - intros [a [b c]];exists (build m r s z);exact (make _ _ _ _ _ late lo a b c).
Qed.

Definition several m q r := exists t s z,joint m q r t s z.
Definition capacity p q r := q+4*r+2<=p /\ 2^(q+2*r)<p+q.

Lemma pow_gap s n (le:s<=n) : 2^s+n<=2^n+s.
Proof. induction le;[lia|rewrite Nat.pow_succ_r';pose proof (positive m);lia]. Qed.
Theorem first_two m q r (late:28<=m) (lo:2<=q) :
   several m q r <-> capacity (Nat.log2 m) q r.
Proof.
  split.
  - intros [t [s [z h]]]. destruct (apart _ _ _ _ _ _ late h) as [a [[b c] d]].
    pose proof (pow_gap _ _ a). unfold capacity;lia.
  - intros [enough next]. exists (build m r (q+2*r) (Nat.log2 m)),(q+2*r),(Nat.log2 m).
    apply make;[exact late|exact lo|lia|unfold spacing;lia|lia].
Qed.

Theorem even_cut m (late:28<=m) : several m 2 1 <-> 2^15<=m.
Proof.
  rewrite first_two by lia. unfold capacity.
  change (8<=Nat.log2 m /\ 16<Nat.log2 m+2 <-> 2^15<=m).
  rewrite (Nat.log2_le_pow2 m 15 ltac:(lia));lia.
Qed.
