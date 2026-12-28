From Stdlib Require Import Arith ZArith Lia Ring.
Require Import PolynomialRows SplitRows ForkModel Minima FixedCosts SlopeBudget Toggle
    MoveTriple ReadIndex.
Open Scope Z_scope.
Local Opaque local.

Definition high h (f:coeffs) := forall j,(3<=j)%nat -> (bits (S (S h))|f j).
Definition state h (f:coeffs) c l q :=
   f O=bits h*c /\ f 1%nat=bits h*l /\ f 2%nat=bits h*q /\
   q mod 2=1 /\ high h f.

Definition live b s y (go:bool) :=
    region y s /\ (1<=s)%nat /\
    exists c l q, state (orderAt s) (local b y s) c l q /\ go=(l mod 2 =? 0).

Lemma upper k y s : (2<=s)%nat -> high (orderAt s) (local k y s).
Proof.
  intros H j J. eapply lower;[|exact (higher k y s j J)];lia.
Qed.

Lemma shifted k y s p : high (orderAt s) (local k y s) ->
    let f:=local k y s in let g:=local k (child y s p) (S s) in
    let M:=bits (orderAt s) in
    exists i j w,
      g O=f O+p*f 1%nat+p*p*f 2%nat+4*M*i /\
      g 1%nat=2*f 1%nat+4*p*f 2%nat+8*M*j /\
      g 2%nat=4*f 2%nat+16*M*w.
Proof.
  intros H f g M.
  apply (shift_core 135 p f g M (moved k y s p)).
  intro j. replace (4*M) with (bits (S (S (orderAt s)))) by
    (rewrite !twice;unfold M;ring).
  exact (H (S (S (S j))) ltac:(lia)).
Qed.

Lemma in_child y s p : region y s -> 0<=p<2 -> region (child y s p) (S s).
Proof. unfold region,child;rewrite twice;intros;nia. Qed.
Lemma h_next s : orderAt (S s)=S (S (orderAt s)).
Proof. unfold orderAt;lia. Qed.

Definition mark k y s m := index k (here y) (depthAt s) m.

Lemma no_more h (M:Z) r : M=bits h -> r mod 2<>0 -> ~(bits (S h)|M*r).
Proof.
  intros -> N [j J]. rewrite twice in J.
  assert (r=j*2) by (apply (proj1 (Z.mul_cancel_l _ _ _ (nonzero h)));rewrite J;ring).
  apply N. rewrite H,Z.mod_mul;lia.
Qed.

(* A child after rescaling has columns M*C, 2M*L, 4M*Q. *)
Definition result (c l:Z) : nat :=
    if negb (c mod 2 =? 0) then O else if negb (l mod 2 =? 0) then 1%nat
    else if c mod 4 =? 0 then 2%nat else O.
Lemma zero_case h (f:coeffs) c : f O=bits h*c -> c mod 2<>0 ->
    (forall j,(1<=j)%nat -> (bits (S h)|f j)) -> tier h O f.
Proof.
  intros C D V. split;[|split;[rewrite C;apply no_more;auto|apply V]].
  intros [|j];[rewrite C;apply Z.divide_factor_l|apply (lower h (S h));[lia|apply V;lia]].
Qed.
Lemma classify h (f:coeffs) c l q :
    f O=bits h*c -> f 1%nat=2*bits h*l -> f 2%nat=4*bits h*q ->
    q mod 2=1 -> high (S (S h)) f ->
    exists v,(v<=S (S h))%nat /\ tier v (result c l) f.
Proof.
  intros C L Q O0 H. unfold result.
  assert (L0:(bits (S h)|f 1%nat)) by (rewrite L,twice;apply Z.divide_factor_l).
  assert (Q0:(bits (S (S h))|f 2%nat)).
  { rewrite Q,!twice. exists q;ring. }
  assert (last:forall j,(2<=j)%nat -> (bits (S (S h))|f j)).
  { intros [|[|[|j]]] E;try lia;[exact Q0|].
    eapply lower;[|apply H;lia];lia. }
  destruct (Z.eqb_spec (c mod 2) 0) as [U|U];cbn [negb].
  2:{ exists h. split;[lia|apply (zero_case _ _ _ C U)].
      intros [|[|j]] J;try lia;[exact L0|eapply lower;[|apply last;lia];lia]. }
  pose proof (Z.div_mod c 2 ltac:(lia)) as C2.
  assert (E:f O=bits (S h)*(c/2)) by (rewrite twice,C;nia).
  assert (D:(bits (S h)|f O)) by (rewrite E;apply Z.divide_factor_l).
  destruct (Z.eqb_spec (l mod 2) 0) as [V|V];cbn [negb].
  2:{ exists (S h). split;[lia|]. split.
      - intros [|[|j]];[exact D|exact L0|eapply lower;[|apply last;lia];lia].
      - split;[rewrite L;apply no_more;[symmetry;apply twice|exact V]|apply last]. }
  assert (L1:(bits (S (S h))|f 1%nat)).
  { pose proof (Z.div_mod l 2 ltac:(lia)). exists (l/2). rewrite L,!twice. nia. }
  pose proof (Z.div_mod c 4 ltac:(lia)) as C4.
  destruct (Z.eqb_spec (c mod 4) 0) as [P|P].
  - exists (S (S h)). split;[lia|]. split.
    + intros [|[|j]];[exists (c/4);rewrite C,!twice;nia|exact L1|apply last;lia].
    + split;[rewrite Q;apply no_more;[rewrite !twice;ring|lia]|].
      intros j J. eapply lower;[|apply H;lia];lia.
  - exists (S h). split;[lia|]. apply (zero_case _ _ _ E).
    + intro A. pose proof (Z.div_mod (c/2) 2 ltac:(lia)).
      apply P,Z.mod_divide;[lia|]. exists ((c/2)/2). lia.
    + intros [|[|j]] J;try lia;[exact L1|apply last;lia].
Qed.


Lemma same_result c d l z : c mod 4=d mod 4 -> l mod 2=z mod 2 ->
    result c l=result d z.
Proof.
  intros E G. unfold result.
  assert (c mod 2=d mod 2).
  { pose proof (Z.div_mod c 4 ltac:(lia)). pose proof (Z.div_mod d 4 ltac:(lia)).
    replace c with (d+(2*(c/4-d/4))*2) by lia. rewrite Z.mod_add;lia. }
  now rewrite H,E,G.
Qed.

Lemma next_state h (f:coeffs) c l q : result c l=2%nat ->
  f O=bits h*c -> f 1%nat=2*bits h*l -> f 2%nat=4*bits h*q ->
  q mod 2=1 -> high (S (S h)) f ->
  exists c' l' q', state (S (S h)) f c' l' q' /\ (l' mod 2 =? 0)=(l mod 4 =? 0).
Proof.
  unfold result. destruct (Z.eqb_spec (c mod 2) 0);[|discriminate].
  destruct (Z.eqb_spec (l mod 2) 0);[|discriminate].
  destruct (Z.eqb_spec (c mod 4) 0);[|discriminate].
  intros _ C L Q V D. exists (c/4),(l/2),q.
  pose proof (Z.div_mod c 4 ltac:(lia)).
  pose proof (Z.div_mod l 2 ltac:(lia)).
  split.
  - unfold state. rewrite !twice. repeat split;auto;nia.
  - replace l with (2*(l/2)) at 2 by lia.
    apply Bool.eq_true_iff_eq. rewrite !Z.eqb_eq.
    rewrite !Z.mod_divide by lia. split;intros [i I];exists i;lia.
Qed.

Definition follow p l := ((l+2*p) mod 4 =? 0).
Definition tag p c l q := result (c+p*l+p*p*q) l.

Lemma take_step k s y c l q p :
    (1<=s<41)%nat -> region y s -> 0<=p<2 ->
    state (orderAt s) (local k y s) c l q ->
    mark k (child y s p) (S s) (tag p c l q) /\
    (tag p c l q=2%nat -> live k (S s) (child y s p) (follow p l)).
Proof.
  intros D Y P [C [L [Q [O0 H]]]].
  destruct (shifted k y s p H) as [u [v [w [X [G J]]]]].
  set (h:=orderAt s) in *. set (g:=local k (child y s p) (S s)) in *.
  set (c0:=c+p*l+p*p*q+4*u). set (l0:=l+2*p*q+4*v). set (q0:=q+4*w).
  assert (C0:g O=bits h*c0) by (rewrite X,C,L,Q;unfold c0;ring).
  assert (L0:g 1%nat=2*bits h*l0) by (rewrite G,L,Q;unfold l0;ring).
  assert (Q0:g 2%nat=4*bits h*q0) by (rewrite J,Q;unfold q0;ring).
  assert (E:q0 mod 2=1) by
    (unfold q0;replace (4*w) with ((2*w)*2) by ring;rewrite Z.mod_add by lia;auto).
  assert (F:l0 mod 4=(l+2*p) mod 4).
  { pose proof (Z.div_mod q 2 ltac:(lia)).
    unfold l0. replace (l+2*p*q+4*v) with ((l+2*p)+(p*(q/2)+v)*4) by nia.
    rewrite Z.mod_add by lia. reflexivity. }
  assert (R:tag p c l q=result c0 l0).
  { unfold tag,c0,l0. apply same_result.
    - rewrite (Z.mul_comm 4),Z.mod_add by lia;easy.
    - replace (l+2*p*q+4*v) with (l+(p*q+2*v)*2) by ring. rewrite Z.mod_add by lia;easy. }
  assert (T:high (S (S h)) g).
  { unfold h,g. rewrite <-h_next. apply upper;lia. }
  pose proof (in_child y s p Y P) as Y0. rewrite R. split.
  - destruct (classify _ _ _ _ _ C0 L0 Q0 E T) as [r [U A]].
    exact (read _ _ _ _ r Y0 ltac:(lia) ltac:(rewrite h_next;exact U) A).
  - intro V. destruct (next_state _ _ _ _ _ V C0 L0 Q0 E T) as [a [b [z [W B]]]].
    split;[assumption|]. split;[lia|]. exists a,b,z.
    rewrite h_next. split;[exact W|]. rewrite B,F;easy.
Qed.
