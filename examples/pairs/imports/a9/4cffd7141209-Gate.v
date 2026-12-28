From Stdlib Require Import Arith PeanoNat List ZArith Bool Lia.
Require Import PolynomialRows Pinch Track PascalJet Cell.
Require RowScale OddArithmetic ShortPrice.
Import ListNotations.
Open Scope Z_scope.

Lemma saturated n k : (n<=k)%nat -> Sums n k=bits n.
Proof.
 intro le. unfold Sums. induction le as [|k l ih].
 - rewrite RowScale.all. unfold OddArithmetic.power,bits. rewrite Nat2Z.inj_pow. reflexivity.
 - change (Z.of_nat (RowScale.ways n k+FlatRoster.bin n (S k))=bits n).
   rewrite FlatRoster.out,Nat.add_0_r by lia. exact ih.
Qed.
Lemma central k : Sums (2*k+1) k=bits (2*k).
Proof.
 pose proof (RowScale.complement (2*k+1) k k ltac:(lia)) as e.
 replace (2*k+1)%nat with (S (2*k)) in e by lia. rewrite OddArithmetic.du in e.
 unfold Sums,bits. replace (RowScale.ways (2*k+1) k) with (OddArithmetic.power (2*k)).
 - unfold OddArithmetic.power. rewrite Nat2Z.inj_pow. reflexivity.
 - replace (2*k+1)%nat with (S (2*k)) by lia. lia.
Qed.

Definition cleared q B c k :=
  forall n z y,0<=z -> 0<=y ->
  Z.of_nat (S n)=q*(c+4*z) -> 2*B=(c+4*z)*y ->
  RowScale.hit n k -> n=(2*k+1)%nat.

Definition top_check (m e s:nat) (b:Z) (xs:list Z) :=
  (1<=?Z.of_nat s) && (Z.of_nat (e+s)<=?Z.of_nat m) &&
  (low e (4*b)=?0) && (high e (4*b) mod 2=?1) && vanish (e+1-4)%nat xs.

Lemma top_ok m a b xs g e s :
  tracks m (a::b::xs) g -> top_check m e s b xs=true ->
  (1<=s)%nat /\ (e+s<=m)%nat /\ exists l,tangent e l g /\ agrees s l (high e (4*b)).
Proof.
 intros t h. unfold top_check in h. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in h.
 split;[lia|]. split;[lia|]. apply (slope m a b xs);intuition lia.
Qed.

Lemma deep n g D k z :
  g (4*z)=D*Sums n k -> RowScale.hit n k -> (bits (2*k)|g (4*z)).
Proof.
 intros eq hit. rewrite eq. apply Z.divide_mul_r.
 pose proof (cast_div _ _ (proj2 (ShortPrice.half_count _ _ hit))) as dv.
 unfold OddArithmetic.power in dv. rewrite Nat2Z.inj_pow in dv. exact dv.
Qed.

(* Test the cells whose constant term already fails at a low precision. *)
Definition stop (m k d:nat) a b xs :=
  (d<=?m)%nat && (d<=?2*k)%nat && negb (low d a=?0) && (low d (4*b)=?0) &&
    vanish (d-4)%nat xs.

Lemma stop_ok m q B c k D g a b xs d :
  (forall n t,Z.of_nat (S n)=q*(c+t) -> g t=D*Sums n k) ->
  tracks m (a::b::xs) g -> stop m k d a b xs=true -> cleared q B c k.
Proof.
 intros eq t check n z y _ _ row _ hit.
 unfold stop in check. rewrite !andb_true_iff,!Nat.leb_le,negb_true_iff,Z.eqb_neq,Z.eqb_eq in check.
 exfalso. eapply (constant _ _ _ _ _ d t);try tauto.
 apply drop with (2*k)%nat;[tauto|].
 exact (deep n g D k z (eq n _ row) hit).
Qed.

(* The aligned class around three can still contain the actual halfway row. *)
Definition home (m k e h:nat) q B c b xs :=
  (c=?3) && (q*3=?Z.of_nat (S (2*k+1))) && (e+h=?2*k)%nat &&
  top_check m e 1 b xs &&
  (3*high (h+2) (2*B) <? low (h+2) (2*B)).

Lemma home_ok m q B c k D g a b xs e h :
  (forall n t,Z.of_nat (S n)=q*(c+t) -> g t=D*Sums n k) ->
  tracks m (a::b::xs) g -> home m k e h q B c b xs=true -> cleared q B c k.
Proof.
 intros eq t check n z y zp yp row prod hit.
 unfold home in check. rewrite !andb_true_iff,!Z.eqb_eq,Nat.eqb_eq,Z.ltb_lt in check.
 destruct check as [[[[ec start] ex] ok] bad]. subst c.
 destruct (top_ok _ _ _ _ _ _ _ t ok) as [_ [_ [l [tg _]]]].
 assert (init:(bits (e+h)|g 0)).
 { rewrite (eq (2*k+1)%nat 0 ltac:(lia)),central,ex. apply Z.divide_factor_r. }
 assert (end0:(bits (e+h)|g (4*z))) by (rewrite ex;exact (deep n g D k z (eq n _ row) hit)).
 destruct (forced e _ g z h tg init end0) as [v ev].
 destruct (Z.eq_dec z 0) as [zero|ne].
 - rewrite zero in row. replace (3+4*0) with 3 in row by ring. lia.
 - assert (u:0<v) by (pose proof (positive h);nia).
   assert (p:2*B=(3+bits (h+2)*v)*y).
   { rewrite prod,ev,concat. change (bits 2) with 4. ring. }
   pose proof (head_bound _ _ _ _ u yp p). lia.
Qed.

(* For c=1 and c=2 we start at a saturated Pascal row. *)
Definition stepWidth (c:Z) h := if c=?1 then (h+2)%nat else (h+1)%nat.
Definition cap c B := if c=?1 then 2*B else B.

Definition splitCheck (m k e h s:nat) q B c D b xs a :=
  ((c=?1) || (c=?2)) && (q*c=?Z.of_nat (S (e+h))) &&
  (e+h<=?k)%nat && (e+h+s<=?2*k)%nat && (s<=?h+1)%nat &&
  top_check m e s b xs && (low s (D+high e (4*b)*a)=?0) &&
  (0<=?a) && (a<?bits s) &&
  (high (stepWidth c h + stepWidth c h) (cap c B) <? a*partner (stepWidth c h) s (cap c B) a).

Lemma split_ok m q B c k D g a b xs e h s den0 r :
  (forall n t,Z.of_nat (S n)=q*(c+t) -> g t=D*Sums n k) ->
  tracks m (a::b::xs) g -> agrees m D den0 ->
  splitCheck m k e h s q B c den0 b xs r=true -> cleared q B c k.
Proof.
 intros eq t price check n z y zp yp row prod hit.
 unfold splitCheck in check.
 rewrite !andb_true_iff,orb_true_iff,!Z.eqb_eq,!Nat.leb_le,!Z.ltb_lt,Z.leb_le in check.
 destruct check as [[[[[[[[[ec start] short] hi] sh] ok] at0] rp] rg] bad].
 destruct (top_ok _ _ _ _ _ _ _ t ok) as [sp [size [l [tg exact0]]]].
 assert (origin:g 0=bits (e+h)*D).
 { rewrite (eq (e+h)%nat 0 ltac:(nia)),saturated by assumption. ring. }
 assert (lift:(bits s|D+l*r)).
 { pose proof (plus s _ _ _ _ (Track.lower m s _ _ ltac:(lia) price) (weight _ _ _ r exact0)) as sum.
   apply zero_test in at0. unfold agrees in sum.
   replace (D+l*r) with (D+r*l-(den0+r*high e (4*b))+(den0+high e (4*b)*r)) by ring.
   apply Z.divide_add_r;assumption. }
 pose proof (drop _ _ _ hi (deep n _ _ _ z (eq n _ row) hit)) as last.
 destruct (lift_digit _ _ _ _ _ _ _ _ tg origin last sh lift) as [u [form bound]].
 assert (up:0<=u) by (pose proof (positive h);nia).
 assert (sz:(s<=stepWidth c h)%nat) by (unfold stepWidth;destruct (c=?1);lia).
 assert (p:cap c B=(1+bits (stepWidth c h)*u)*y).
 { unfold cap,stepWidth. rewrite form in prod. destruct ec as [-> | ->].
   - rewrite Z.eqb_refl,concat. change (bits 2) with 4. rewrite prod. ring.
   - change (B=(1+bits (h+1)*u)*y). rewrite concat. change (bits 1) with 2.
     apply (proj1 (Z.mul_cancel_l _ _ 2 ltac:(lia))). rewrite prod. ring. }
 pose proof (pinch _ _ _ _ _ _ sz (conj rp rg) up yp bound p). lia.
Qed.
