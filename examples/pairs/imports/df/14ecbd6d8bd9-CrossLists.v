From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps JoinPrefix EighteenRows SortedGap.
Local Open Scope nat_scope.
Require Import OddPositions PolynomialRows SplitRows.
Local Open Scope Z_scope.
Require Import Ends16.

Definition edge : Z := 71270956347639663183344833733737206947259898953258040765409527664537244849863498.
Record record := ticket { fromD:nat; toD:nat; high:nat; row:Z; a:Z; b:Z; c:Z }.
Definition modulus d := bits (4+d) * fst X * fst Y.
Definition guard (t:record) :=
  let M:=modulus (fromD t) in
    (a t*bits (4+fromD t) mod M=?0) && (b t*fst X mod M=?0) &&
    (c t*fst Y mod M=?0) && ((a t+b t+c t-1) mod M=?0).
Definition leftList (t:record) :=
  let M:=modulus (fromD t) in
  flat_map (fun r=>map (fun x=>(edge-(a t*r+b t*x)) mod M) (snd X)) roots.
Definition rightList (t:record) :=
  let M:=modulus (fromD t) in map (fun y=>c t*y mod M) (snd Y).
Definition checkGap t :=
  guard t && apart (modulus (fromD t)) (row t-edge) (leftList t) (rightList t).

Lemma weight M d w i x (h:(M|w*d)) (e:(d|i-x)) : (M|w*i-w*x).
Proof.
  destruct h as [r H],e as [v E].
  exists (r*v);replace (r*v*M) with ((r*M)*v) by ring.
  rewrite <-H;replace (w*d*v) with (w*(v*d)) by ring. rewrite <-E;ring.
Qed.
Lemma same M u v (pos:0<M) (h:(M|u-v)) : u mod M=v mod M.
Proof.
  destruct h as [s E];replace u with (v+s*M) at 1 by lia;apply Z.mod_add;lia.
Qed.
Lemma representative x d (pos:0<d) : (d|x mod d-x).
Proof. rewrite Z.mod_eq by lia;exists (-(x/d));ring. Qed.

Lemma identity M e x v y u a' b' c' (pos:0<M)
   (A:(M|a'*v-a'*x)) (B:(M|b'*y-b'*x)) (C:(M|c'*u-c'*x))
   (sum:(M|a'+b'+c'-1)) :
    (((e-(a'*v+b'*y)) mod M)+(x-e)) mod M=c'*u mod M.
Proof.
  rewrite Z.add_mod_idemp_l by lia. apply same;[easy|].
  replace (e-(a'*v+b'*y)+(x-e)-c'*u) with
    (-(((a'*v-a'*x)+(b'*y-b'*x))+(c'*u-c'*x)+(a'+b'+c'-1)*x)) by ring.
  apply Z.divide_opp_r,Z.divide_add_r;
    [apply Z.divide_add_r;[apply Z.divide_add_r|]|apply Z.divide_mul_l];easy.
Qed.

Lemma from_left (I J:list Z) (x y:Z) (f:Z->Z->Z) (m:In x I) (n:In y J) :
    In (f x y) (flat_map (fun p=>map (f p) J) I).
Proof. apply in_flat_map;exists x;split;[easy|apply in_map;easy]. Qed.
Lemma left_hit t v x (m:In v roots) (n:In x (snd X)) :
    In ((edge-(a t*v+b t*x)) mod modulus (fromD t)) (leftList t).
Proof.
  exact (from_left _ _ _ _ (fun r s=>(edge-(a t*r+b t*s)) mod modulus (fromD t)) m n).
Qed.
Lemma right_hit t y (h:In y (snd Y)) :
   In (c t*y mod modulus (fromD t)) (rightList t).
Proof. exact (in_map (fun w=>c t*w mod modulus (fromD t)) _ y h). Qed.
Local Opaque roots X Y bits edge.
Lemma distance t n (fit:bank n) (low:edge<=Z.of_nat n)
   (d:(fromD t<=184)%nat) (zero:zeroAt n (fromD t))
   (check:checkGap t=true) : row t<=Z.of_nat n.
Proof.
  destruct (binary n (fromD t) d zero) as [v [V drop]].
  destruct (both _ fit) as [l r].
  set (x:=Z.of_nat n) in *.
  set (M:=modulus (fromD t)).
  assert (big:0<fst X /\ 0<fst Y) by (rewrite (proj1 size),(proj1 (proj2 size));lia).
  assert (pos:0<M) by (unfold M,modulus;pose proof (positive (4+fromD t));nia).
  set (u:=x mod fst X). set (w:=x mod fst Y).
  set (alpha:=(edge-(a t*v+b t*u)) mod M).
  set (beta:=c t*w mod M).
  assert (left:In alpha (leftList t)).
  { exact (left_hit t v u V l). }
  assert (right:In beta (rightList t)).
  { exact (right_hit t w r). }
  apply andb_true_iff in check. destruct check as [key gap].
  unfold guard in key;fold M in key.
  rewrite !andb_true_iff,!Z.eqb_eq,!Z.mod_divide in key by lia.
  destruct key as [[[ka kb] kc] sum].
  assert (E:(alpha+(x-edge)) mod M=beta).
  { exact (identity M edge x v u w _ _ _ pos (weight _ _ _ _ _ ka drop)
     (weight _ _ _ _ _ kb (representative _ _ (proj1 big)))
     (weight _ _ _ _ _ kc (representative _ _ (proj2 big))) sum). }
  assert (L:0<=alpha) by (unfold alpha;apply Z.mod_pos_bound;exact pos).
  assert (U:0<=beta<M) by (apply Z.mod_pos_bound;exact pos).
  pose proof (isolated M (row t-edge) _ _ _ _ (x-edge) pos gap left right L U ltac:(lia) E).
  lia.
Qed.
