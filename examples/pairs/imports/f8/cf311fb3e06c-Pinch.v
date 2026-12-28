From Stdlib Require Import Arith PeanoNat ZArith Bool Lia.
Require Import PolynomialRows.
Open Scope Z_scope.

Definition low (s:nat) (x:Z) := Z.land x (Z.ones (Z.of_nat s)).
Definition high (s:nat) (x:Z) := Z.shiftr x (Z.of_nat s).
Lemma lo s x : low s x=x mod bits s.
Proof. unfold low,bits. rewrite Z.land_ones by lia. auto. Qed.
Lemma hi s x : high s x=x/bits s.
Proof. unfold high,bits. rewrite Z.shiftr_div_pow2 by lia. auto. Qed.
Lemma keep s x : (bits s | x-low s x).
Proof. exact (erase s x). Qed.
Lemma depth_le a b : (a<=b)%nat -> (bits a | bits b).
Proof.
 intro h. replace b with ((b-a)+a)%nat by lia. rewrite concat. apply Z.divide_factor_r.
Qed.
Lemma drop a b (x:Z) : (a<=b)%nat -> (bits b|x) -> (bits a|x).
Proof. intros h u. exact (Z.divide_trans _ _ _ (depth_le a b h) u). Qed.
Lemma same_low s x y : (bits s|x-y) -> low s x=low s y.
Proof.
 intros [k e]. rewrite !lo. replace x with (y+k*bits s) by lia. apply Z.mod_add,nonzero.
Qed.
Lemma range_low s x : 0<=low s x<bits s.
Proof. rewrite lo. apply Z.mod_pos_bound,positive. Qed.
Lemma bound_low s x : 0<=x -> low s x<=x.
Proof. intro h. rewrite lo. exact (Z.mod_le _ _ h (positive s)). Qed.

(* An odd number can be cancelled in a binary divisibility test. *)
Lemma cancel_odd s x y : (bits s | (2*x+1)*y) -> (bits s | y).
Proof.
 induction s as [|s ih];intro d;[apply Z.divide_1_l|].
 replace (S s) with (1+s)%nat in d |- * by lia. rewrite concat in d |- *.
 change (2*bits s | (2*x+1)*y) in d.
 assert (h:(bits s | (2*x+1)*y)) by (eapply Z.divide_trans;[apply Z.divide_factor_r|exact d]).
 destruct (ih h) as [k e]. destruct d as [a f]. subst y.
 assert (q:(2*x+1)*k=2*a).
 { apply (proj1 (Z.mul_cancel_r _ _ (bits s) (nonzero s))). nia. }
 exists (a-x*k). change (k*bits s=(a-x*k)*(2*bits s)).
 replace (k*bits s) with ((a-x*k)*2*bits s) by (f_equal;nia). ring.
Qed.
Lemma odd_drop s d y : d mod 2=1 -> (bits s | d*y) -> (bits s | y).
Proof.
 intro h. replace d with (2*(d/2)+1) by (pose proof (Z.div_mod d 2 ltac:(lia));lia).
 apply cancel_odd.
Qed.

(* A small residue of the missing factor encodes a lower bound for
   the unknown cofactor as well. No bound on the size of N is assumed. *)
Definition partner (b s:nat) (N a:Z) := low s (high b N - a*low s N).
Definition blocks (b s:nat) (N a:Z) :=
  high (b+b) N < a*partner b s N a.

Lemma pinch b s N a t y :
   (s<=b)%nat -> 0<=a<bits s -> 0<=t -> 0<=y ->
   (bits s|t-a) -> N=(1+bits b*t)*y ->
   a*partner b s N a<=high (b+b) N.
Proof.
 intros size ran pos yp residue prod.
 assert (t0:low s t=a).
 { rewrite (same_low s t a residue),lo. now apply Z.mod_small. }
 assert (small:a<=t) by (rewrite <-t0;now apply bound_low).
 assert (shift:high b N=high b y+t*y).
 { rewrite !hi. replace N with (y+t*y*bits b) by (rewrite prod;ring).
   apply Z.div_add,nonzero. }
 assert (low_y:low s N=low s y).
 { apply same_low. apply drop with b;[assumption|]. exists (t*y). rewrite prod. ring. }
 assert (p:partner b s N a=low s (high b y)).
 { unfold partner. rewrite low_y,shift. apply same_low.
   replace (high b y+t*y-a*low s y-high b y) with ((t-a)*y+a*(y-low s y)) by ring.
   apply Z.divide_add_r;[apply Z.divide_mul_l;assumption|apply Z.divide_mul_r,keep]. }
 assert (lb:bits b*partner b s N a<=y).
 { rewrite p,!hi. pose proof (positive b).
   pose proof (bound_low s (y/bits b) (Z.div_pos _ _ yp H)).
   pose proof (Z.div_mod y (bits b) (nonzero b)).
   pose proof (Z.mod_pos_bound y _ H). nia. }
 rewrite hi. apply Z.div_le_lower_bound;[apply positive|]. rewrite concat.
 replace (bits b*bits b*(a*partner b s N a)) with
   (bits b*a*(bits b*partner b s N a)) by ring.
 eapply Z.le_trans with (bits b*a*y).
 - apply Z.mul_le_mono_nonneg_l;[pose proof (positive b);nia|assumption].
 - rewrite prod. apply Z.mul_le_mono_nonneg_r;[auto|pose proof (positive b);nia].
Qed.

Lemma head_bound b N z y :
  0<z -> 0<=y -> N=(3+bits b*z)*y -> low b N<=3*high b N.
Proof.
 intros pos yp prod.
 assert (m:low b N=low b (3*y)).
 { apply same_low. exists (z*y). rewrite prod;ring. }
 assert (v:y<=high b N).
 { rewrite hi. apply Z.div_le_lower_bound;[apply positive|].
   rewrite prod. apply Z.mul_le_mono_nonneg_r;[auto|pose proof (positive b);nia]. }
 rewrite m. eapply Z.le_trans; [apply bound_low;lia|lia].
Qed.
