(* Check the supplied integer residues. Exponents and valuations are
   certificate inputs. Arithmetic below proves exactly what the checks imply. *)
From Stdlib Require Import Arith ZArith Bool List Lia.
Require Import LiftBits WordRows Readings53 Decode53.
Open Scope Z_scope.

Definition cut p x := Z.land x (Z.ones p).
Lemma cut_ok p x (pos:0<=p) : same p (cut p x) x.
Proof.
  apply mod_iff;[lia|]. unfold cut;rewrite Z.land_ones by lia.
  apply Z.mod_mod. pose proof (Z.pow_pos_nonneg 2 p ltac:(lia) pos);lia.
Qed.
Lemma cut_zero p x y (pos:0<=p) (test:cut p (x-y)=0) : same p x y.
Proof.
  unfold cut in test. rewrite Z.land_ones in test by lia. unfold same. apply Z.mod_divide;[|exact test].
  pose proof (Z.pow_pos_nonneg 2 p ltac:(lia) pos);lia.
Qed.

Fixpoint check_pos p (i:positive) :=
  match i with
  | xH=>25
  | xO m=>let z:=check_pos p m in cut p (z*z)
  | xI m=>let z:=check_pos p m in cut p (25*z*z)
  end.
Definition rep p n := match n with Z.pos i=>check_pos p i | _=>1 end.

Lemma rep_ok p n (pos:0<=p) (nonneg:0<=n) : same p (rep p n) (25^n).
Proof.
  destruct n as [|i|i];[apply refl| |lia].
  cbn [rep]. clear nonneg. induction i as [j ih|j ih|].
  - cbn [check_pos]. eapply chain;[apply cut_ok;exact pos|].
    replace (Z.pos j~1) with (1+Z.pos j+Z.pos j) by lia.
    rewrite !Z.pow_add_r by lia. apply mul;[apply mul;[apply refl|exact ih]|exact ih].
  - cbn [check_pos]. eapply chain;[apply cut_ok;exact pos|].
    replace (Z.pos j~0) with (Z.pos j+Z.pos j) by lia.
    rewrite Z.pow_add_r by lia;now apply mul.
  - apply refl.
Qed.

Definition test_tag w p x t :=
  (0<=?order t) && (0<=?stamp t) && (order t+(p+3)<=?w) &&
  (unit t mod 2 =? 1) &&
  (cut (order t+(p+3)) (x-2^order t*unit t)=?0) &&
  (cut (p+3) (unit t*unit t-rep (p+3) (stamp t))=?0).

Theorem accept w p x t z (pos:0<=p) (close:same w z x) (h:test_tag w p x t=true) :
    line p z (order t) (stamp t).
Proof.
  unfold test_tag in h. rewrite !Bool.andb_true_iff,!Z.leb_le,!Z.eqb_eq in h.
  destruct h as [[[[[pv pe] room] odd] read] power].
  apply cut_zero in read;[|lia]. apply cut_zero in power;[|lia].
  assert (sig:same (p+3) (unit t^2) (25^stamp t)).
  { replace (unit t^2) with (unit t*unit t) by ring.
    eapply chain;[exact power|apply rep_ok;lia]. }
  split;[exact pv|]. split;[exact pe|].
  pose proof (chain _ _ _ _ (lower (order t+(p+3)) w _ _ ltac:(lia) close) read) as value.
  destruct value as [a eq]. rewrite Z.pow_add_r in eq by lia.
  set (u:=a*2^(p+3)+unit t).
  assert (form:z=2^order t*u) by (unfold u;nia).
  assert (copy:same (p+3) u (unit t)) by (exists a;unfold u;ring).
  pose proof (lower 1 (p+3) _ _ ltac:(lia) copy) as same_odd.
  apply mod_iff in same_odd;[|lia].
  exists u. split;[exact (eq_trans same_odd odd)|]. split;[exact form|].
  eapply chain;[|exact sig]. apply LiftBits.power;[exact copy|lia].
Qed.

Theorem combine_tags p a b u v (x:line p a (order u) (stamp u)) (y:line p b (order v) (stamp v)) :
    line p (a*b) (order (add_tag u v)) (stamp (add_tag u v)).
Proof.
  change (line p (a*b) (order u+order v) (stamp u+stamp v)).
  destruct x as [o [e [r [l [f h]]]]]. destruct y as [s [d [t [k [g n]]]]].
  split;[lia|]. split;[lia|]. exists (r*t). split.
  - rewrite Z.mul_mod,l,k by lia. reflexivity.
  - rewrite !Z.pow_add_r by lia. split;[rewrite f,g;ring|].
    rewrite Z.pow_mul_l. now apply mul.
Qed.
