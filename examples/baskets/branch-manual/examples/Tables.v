From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems TwoPencils.

Fixpoint allTests (n:nat) (p:nat -> bool) :=
  match n with 0 => true | S x => allTests x p && p x end.

Lemma allTests_iff n p : allTests n p=true <-> forall i,i<n -> p i=true.
Proof.
  induction n as [|n ih].
  - split;intros;try reflexivity;lia.
  - cbn [allTests]. rewrite Bool.andb_true_iff,ih. split.
    + intros [h l] i hi. destruct (Nat.eq_dec i n) as [->|ne];[exact l|apply h;lia].
    + intro h. split;[intros i hi|];apply h;lia.
Qed.

Definition cellOK (g:Grid) (m d:nat) :=
  if m=?0 then sameN (g m d) 1 else if m<?d then sameN (g m d) 0
  else sameN (g m d) (g m (S d)+g (m-d) d).

Theorem tableCheck n g
    (h:allTests (S n) (fun m=>allTests (S n) (fun i=>cellOK g m (S i)))=true) :
    Table n g.
Proof.
  intros m d l p u. unfold leN,successor in l,u. change (0<d) in p.
  destruct d as [|i];[lia|].
  pose proof (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) h m (ltac:(lia))) i (ltac:(lia))) as t.
  unfold Cell,both,implies,eqN,leN,ltN,zero,one,addN,minus,successor.
  unfold cellOK,sameN in t.
  destruct (m=?0) eqn:e.
  - apply Nat.eqb_eq in e,t. lia.
  - apply Nat.eqb_neq in e. destruct (m<?S i) eqn:v;apply Nat.eqb_eq in t;
      [apply Nat.ltb_lt in v|apply Nat.ltb_ge in v];lia.
Qed.

Theorem countCheck k g a b w
    (grid:Table (Room k) g) (lo:(2<=?k)=true)
    (manuals:ReadCount k g=a) (plans:Orders k=b) (fit:(a<=?power w)=true)
    (tight:((w=?0)||(power (w-1)<?a))=true) :
    Manuals k=a /\ Layouts k=b /\ CanLabel (Manuals k) (power w) /\
      (w=0 \/ ~ CanLabel (Manuals k) (power (w-1))).
Proof.
  apply Nat.leb_le in lo,fit.
  assert (v:Manuals k=a) by exact (eq_trans (read_law _ _ grid) manuals).
  assert (t:Layouts k=b) by exact (eq_trans (order_law _ lo) plans).
  rewrite v,t. split;[reflexivity|]. split;[reflexivity|].
  split;[exact (proj2 (RunNames.bits_law _ _) fit)|].
  rewrite orb_true_iff,Nat.eqb_eq,Nat.ltb_lt in tight.
  destruct tight as [p|p];[left;exact p|]. right. intro x.
  apply (proj1 (RunNames.bits_law _ _)) in x. unfold leN in x. lia.
Qed.

Theorem siteCheck k r key (m:mass r=Room k) (v:legal false 2 r=true)
    (c:(3<=?oddCount r)=true) (s:sorted r=key) :
    member (Wins off k) r /\ member (Wins lit k) key /\ Reorder r key.
Proof.
  apply Nat.leb_le in c. subst key.
  assert (p:member (Wins off k) r) by exact (proj2 (list_law off k r) (conj (conj m v) c)).
  exact (conj p (canonical_law k r p)).
Qed.

Theorem differenceCheck r t d x y (u:copies d r=x) (v:copies d t=y) (l:(x=?y)=false) :
    copies d r=x /\ copies d t=y /\ ~ Reorder r t.
Proof.
  split;[exact u|]. split;[exact v|]. intro h. apply Nat.eqb_neq in l.
  exact (l (eq_trans (eq_sym u) (eq_trans (h d) v))).
Qed.

Theorem equalCheck k r t (p:member (Wins off k) r) (q:member (Wins off k) t)
    (v:sorted r=sorted t) : Reorder r t.
Proof. exact (proj1 (quotient_law k r t p q) v). Qed.

Theorem refusalCheck k r (z:oddCount r=1) : ~member (Wins off k) r.
Proof.
  intro p. assert (x:3<=oddCount r) by exact (proj2 (proj1 (list_law _ _ _) p)). lia.
Qed.

(* Internal positions start at zero. The lamp goes from i to S i. *)
Fixpoint edgeRight (r:Row) (i:nat) :=
  match r with []=>false | x::t=>if i<?x then S i<?x else edgeRight t (i-x) end.

Definition Card n k r (v:Row) :=
  NoDup v /\ length v<=k /\ (forall i,In i v -> i<n) /\
  forall i,i<n -> edgeRight r i=true -> In i v \/ In (S i) v.

Definition checkedMap n r t (p q:View) :=
  allTests n (fun i => (p i<?n) && sameN (q (p i)) i &&
    (negb (edgeRight r i) || ((S i<?n) && edgeRight t (p i) && sameN (p (S i)) (S (p i))))).

Definition Carries n k r t (p q:View) :=
  forall v,Card n k r v -> Card n k t (map p v) /\ map q (map p v)=v.

Theorem mappingCheck n r t p q (h:checkedMap n r t p q=true) :
    forall i,i<n -> (p i<n /\ q (p i)=i) /\
      (edgeRight r i=true -> (S i<n /\ edgeRight t (p i)=true) /\ p (S i)=S (p i)).
Proof.
  intros i hi. pose proof (proj1 (allTests_iff _ _) h i hi) as u.
  unfold sameN in u. rewrite !andb_true_iff,orb_true_iff,negb_true_iff,!andb_true_iff,!Nat.eqb_eq,!Nat.ltb_lt in u.
  destruct u as [a [b|b]];split;try assumption;intros;congruence.
Qed.

Theorem transferCheck n k r t p q
    (h:checkedMap n r t p q=true) (l:checkedMap n t r q p=true) :
    Carries n k r t p q.
Proof.
  intros v [fresh [lengthOk [ok covers]]].
  pose proof (mappingCheck _ _ _ _ _ h) as a. pose proof (mappingCheck _ _ _ _ _ l) as b.
  assert (clean:forall xs:Row,NoDup xs -> (forall i,In i xs -> i<n) ->
      NoDup (map p xs) /\ map q (map p xs)=xs).
  { intros xs f. induction f as [|i tail absence nodup ih];intro z.
    - split;[constructor|reflexivity].
    - pose proof (proj2 (proj1 (a i (z i (or_introl eq_refl))))) as left.
      assert (u:forall j,In j tail -> j<n) by (intros j e;apply z;right;exact e).
      destruct (ih u) as [s w]. cbn [map]. rewrite left,w. split;[|reflexivity].
      constructor;[|exact s]. intro hit. apply in_map_iff in hit. destruct hit as [j [e jt]].
      pose proof (proj2 (proj1 (a j (u j jt)))) as eq. rewrite e,left in eq. congruence. }
  destruct (clean v fresh ok) as [s u]. split;[|exact u].
  split;[exact s|]. split;[rewrite length_map;exact lengthOk|]. split.
  - intros i hi. apply in_map_iff in hi. destruct hi as [j [<- jv]]. exact (proj1 (proj1 (a j (ok j jv)))).
  - intros j hj edge. destruct (b j hj) as [[z back] step].
    destruct (step edge) as [[j1 hit] right].
    destruct (covers (q j) z hit) as [v1|v2].
    + left. apply in_map_iff. exists (q j). tauto.
    + right. apply in_map_iff. exists (S (q j)). split;[rewrite <- right;exact (proj2 (proj1 (b _ j1)))|exact v2].
Qed.

Theorem mapCheck n k r t p q
    (h:checkedMap n r t p q=true) (l:checkedMap n t r q p=true) :
    Carries n k r t p q /\ Carries n k t r q p.
Proof. exact (conj (transferCheck _ _ _ _ _ _ h l) (transferCheck _ _ _ _ _ _ l h)). Qed.
Definition panel4 (i j : nat) := nth j (nth i [[0;1;1;1;1;1;1;1;1;1;1];[0;1;0;0;0;0;0;0;0;0;0];[0;2;1;0;0;0;0;0;0;0;0];[0;3;1;1;0;0;0;0;0;0;0];[0;5;2;1;1;0;0;0;0;0;0];[0;7;2;1;1;1;0;0;0;0;0];[0;11;4;2;1;1;1;0;0;0;0];[0;15;4;2;1;1;1;1;0;0;0];[0;22;7;3;2;1;1;1;1;0;0];[0;30;8;4;2;1;1;1;1;1;0]] []) 0.
Theorem grid_4 : Table 9 panel4.
Proof. exact (tableCheck 9 panel4 eq_refl). Qed.
Theorem count_4 : Manuals 4=1 /\ Layouts 4=1 /\ CanLabel (Manuals 4) (power 0) /\ (0=0 \/ ~ CanLabel (Manuals 4) (power (0-1))).
Proof. exact (countCheck 4 panel4 1 1 0 grid_4 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition panel5 (i j : nat) := nth j (nth i [[0;1;1;1;1;1;1;1;1;1;1;1;1];[0;1;0;0;0;0;0;0;0;0;0;0;0];[0;2;1;0;0;0;0;0;0;0;0;0;0];[0;3;1;1;0;0;0;0;0;0;0;0;0];[0;5;2;1;1;0;0;0;0;0;0;0;0];[0;7;2;1;1;1;0;0;0;0;0;0;0];[0;11;4;2;1;1;1;0;0;0;0;0;0];[0;15;4;2;1;1;1;1;0;0;0;0;0];[0;22;7;3;2;1;1;1;1;0;0;0;0];[0;30;8;4;2;1;1;1;1;1;0;0;0];[0;42;12;5;3;2;1;1;1;1;1;0;0];[0;56;14;6;3;2;1;1;1;1;1;1;0]] []) 0.
Theorem grid_5 : Table 11 panel5.
Proof. exact (tableCheck 11 panel5 eq_refl). Qed.
Theorem count_5 : Manuals 5=2 /\ Layouts 5=7 /\ CanLabel (Manuals 5) (power 1) /\ (1=0 \/ ~ CanLabel (Manuals 5) (power (1-1))).
Proof. exact (countCheck 5 panel5 2 7 1 grid_5 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition panel8 (i j : nat) := nth j (nth i [[0;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[0;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;2;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;3;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;5;2;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;7;2;1;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;11;4;2;1;1;1;0;0;0;0;0;0;0;0;0;0;0;0];[0;15;4;2;1;1;1;1;0;0;0;0;0;0;0;0;0;0;0];[0;22;7;3;2;1;1;1;1;0;0;0;0;0;0;0;0;0;0];[0;30;8;4;2;1;1;1;1;1;0;0;0;0;0;0;0;0;0];[0;42;12;5;3;2;1;1;1;1;1;0;0;0;0;0;0;0;0];[0;56;14;6;3;2;1;1;1;1;1;1;0;0;0;0;0;0;0];[0;77;21;9;5;3;2;1;1;1;1;1;1;0;0;0;0;0;0];[0;101;24;10;5;3;2;1;1;1;1;1;1;1;0;0;0;0;0];[0;135;34;13;7;4;3;2;1;1;1;1;1;1;1;0;0;0;0];[0;176;41;17;8;5;3;2;1;1;1;1;1;1;1;1;0;0;0];[0;231;55;21;11;6;4;3;2;1;1;1;1;1;1;1;1;0;0];[0;297;66;25;12;7;4;3;2;1;1;1;1;1;1;1;1;1;0]] []) 0.
Theorem grid_8 : Table 17 panel8.
Proof. exact (tableCheck 17 panel8 eq_refl). Qed.
Theorem count_8 : Manuals 8=21 /\ Layouts 8=411 /\ CanLabel (Manuals 8) (power 5) /\ (5=0 \/ ~ CanLabel (Manuals 8) (power (5-1))).
Proof. exact (countCheck 8 panel8 21 411 5 grid_8 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition panel10 (i j : nat) := nth j (nth i [[0;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[0;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;2;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;3;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;5;2;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;7;2;1;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;11;4;2;1;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;15;4;2;1;1;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;22;7;3;2;1;1;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;30;8;4;2;1;1;1;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;42;12;5;3;2;1;1;1;1;1;0;0;0;0;0;0;0;0;0;0;0;0];[0;56;14;6;3;2;1;1;1;1;1;1;0;0;0;0;0;0;0;0;0;0;0];[0;77;21;9;5;3;2;1;1;1;1;1;1;0;0;0;0;0;0;0;0;0;0];[0;101;24;10;5;3;2;1;1;1;1;1;1;1;0;0;0;0;0;0;0;0;0];[0;135;34;13;7;4;3;2;1;1;1;1;1;1;1;0;0;0;0;0;0;0;0];[0;176;41;17;8;5;3;2;1;1;1;1;1;1;1;1;0;0;0;0;0;0;0];[0;231;55;21;11;6;4;3;2;1;1;1;1;1;1;1;1;0;0;0;0;0;0];[0;297;66;25;12;7;4;3;2;1;1;1;1;1;1;1;1;1;0;0;0;0;0];[0;385;88;33;16;9;6;4;3;2;1;1;1;1;1;1;1;1;1;0;0;0;0];[0;490;105;39;18;10;6;4;3;2;1;1;1;1;1;1;1;1;1;1;0;0;0];[0;627;137;49;24;13;8;5;4;3;2;1;1;1;1;1;1;1;1;1;1;0;0];[0;792;165;60;27;15;9;6;4;3;2;1;1;1;1;1;1;1;1;1;1;1;0]] []) 0.
Theorem grid_10 : Table 21 panel10.
Proof. exact (tableCheck 21 panel10 eq_refl). Qed.
Theorem count_10 : Manuals 10=68 /\ Layouts 10=3949 /\ CanLabel (Manuals 10) (power 7) /\ (7=0 \/ ~ CanLabel (Manuals 10) (power (7-1))).
Proof. exact (countCheck 10 panel10 68 3949 7 grid_10 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition leftRow0 : Row := [3;3;3;2].
Definition key0_0 : Row := [2;3;3;3].
Theorem site_0_0 : member (Wins off 5) leftRow0 /\ member (Wins lit 5) key0_0 /\ Reorder leftRow0 key0_0.
Proof. exact (siteCheck 5 leftRow0 key0_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rightRow0 : Row := [2;3;3;3].
Definition key0_1 : Row := [2;3;3;3].
Theorem site_0_1 : member (Wins off 5) rightRow0 /\ member (Wins lit 5) key0_1 /\ Reorder rightRow0 key0_1.
Proof. exact (siteCheck 5 rightRow0 key0_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition direct0 (i : nat) := nth i [2;3;4;5;6;7;8;9;10;0;1] 0.
Definition inverse0 (i : nat) := nth i [9;10;0;1;2;3;4;5;6;7;8] 0.
Theorem match_0 : Reorder leftRow0 rightRow0.
Proof. exact (equalCheck 5 leftRow0 rightRow0 (proj1 site_0_0) (proj1 site_0_1) eq_refl). Qed.
Theorem move_0 : Carries 11 5 leftRow0 rightRow0 direct0 inverse0 /\ Carries 11 5 rightRow0 leftRow0 inverse0 direct0.
Proof. exact (mapCheck 11 5 leftRow0 rightRow0 direct0 inverse0 eq_refl eq_refl). Qed.
Definition leftRow1 : Row := [3;3;3;2].
Definition key1_0 : Row := [2;3;3;3].
Theorem site_1_0 : member (Wins off 5) leftRow1 /\ member (Wins lit 5) key1_0 /\ Reorder leftRow1 key1_0.
Proof. exact (siteCheck 5 leftRow1 key1_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rightRow1 : Row := [3;3;5].
Definition key1_1 : Row := [3;3;5].
Theorem site_1_1 : member (Wins off 5) rightRow1 /\ member (Wins lit 5) key1_1 /\ Reorder rightRow1 key1_1.
Proof. exact (siteCheck 5 rightRow1 key1_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem miss_1 : copies 2 leftRow1=1 /\ copies 2 rightRow1=0 /\ ~ Reorder leftRow1 rightRow1.
Proof. exact (differenceCheck leftRow1 rightRow1 2 1 0 eq_refl eq_refl eq_refl). Qed.
Definition leftRow2 : Row := [3;3;3].
Definition key2_0 : Row := [3;3;3].
Theorem site_2_0 : member (Wins off 4) leftRow2 /\ member (Wins lit 4) key2_0 /\ Reorder leftRow2 key2_0.
Proof. exact (siteCheck 4 leftRow2 key2_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rightRow2 : Row := [3;3;3].
Definition key2_1 : Row := [3;3;3].
Theorem site_2_1 : member (Wins off 4) rightRow2 /\ member (Wins lit 4) key2_1 /\ Reorder rightRow2 key2_1.
Proof. exact (siteCheck 4 rightRow2 key2_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition direct2 (i : nat) := nth i [0;1;2;3;4;5;6;7;8] 0.
Definition inverse2 (i : nat) := nth i [0;1;2;3;4;5;6;7;8] 0.
Theorem match_2 : Reorder leftRow2 rightRow2.
Proof. exact (equalCheck 4 leftRow2 rightRow2 (proj1 site_2_0) (proj1 site_2_1) eq_refl). Qed.
Theorem move_2 : Carries 9 4 leftRow2 rightRow2 direct2 inverse2 /\ Carries 9 4 rightRow2 leftRow2 inverse2 direct2.
Proof. exact (mapCheck 9 4 leftRow2 rightRow2 direct2 inverse2 eq_refl eq_refl). Qed.
Definition leftRow3 : Row := [2;9].
Theorem site_3_0 : ~ member (Wins off 5) leftRow3.
Proof. exact (refusalCheck 5 leftRow3 eq_refl). Qed.
Definition rightRow3 : Row := [3;3;5].
Definition key3_1 : Row := [3;3;5].
Theorem site_3_1 : member (Wins off 5) rightRow3 /\ member (Wins lit 5) key3_1 /\ Reorder rightRow3 key3_1.
Proof. exact (siteCheck 5 rightRow3 key3_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition leftRow4 : Row := [11].
Theorem site_4_0 : ~ member (Wins off 5) leftRow4.
Proof. exact (refusalCheck 5 leftRow4 eq_refl). Qed.
Definition rightRow4 : Row := [2;9].
Theorem site_4_1 : ~ member (Wins off 5) rightRow4.
Proof. exact (refusalCheck 5 rightRow4 eq_refl). Qed.
Definition leftRow5 : Row := [3;5;2;2;5].
Definition key5_0 : Row := [2;2;3;5;5].
Theorem site_5_0 : member (Wins off 8) leftRow5 /\ member (Wins lit 8) key5_0 /\ Reorder leftRow5 key5_0.
Proof. exact (siteCheck 8 leftRow5 key5_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rightRow5 : Row := [2;3;5;5;2].
Definition key5_1 : Row := [2;2;3;5;5].
Theorem site_5_1 : member (Wins off 8) rightRow5 /\ member (Wins lit 8) key5_1 /\ Reorder rightRow5 key5_1.
Proof. exact (siteCheck 8 rightRow5 key5_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition direct5 (i : nat) := nth i [2;3;4;5;6;7;8;9;0;1;15;16;10;11;12;13;14] 0.
Definition inverse5 (i : nat) := nth i [8;9;0;1;2;3;4;5;6;7;12;13;14;15;16;10;11] 0.
Theorem match_5 : Reorder leftRow5 rightRow5.
Proof. exact (equalCheck 8 leftRow5 rightRow5 (proj1 site_5_0) (proj1 site_5_1) eq_refl). Qed.
Theorem move_5 : Carries 17 8 leftRow5 rightRow5 direct5 inverse5 /\ Carries 17 8 rightRow5 leftRow5 inverse5 direct5.
Proof. exact (mapCheck 17 8 leftRow5 rightRow5 direct5 inverse5 eq_refl eq_refl). Qed.
Definition leftRow6 : Row := [3;9;9].
Definition key6_0 : Row := [3;9;9].
Theorem site_6_0 : member (Wins off 10) leftRow6 /\ member (Wins lit 10) key6_0 /\ Reorder leftRow6 key6_0.
Proof. exact (siteCheck 10 leftRow6 key6_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rightRow6 : Row := [5;5;11].
Definition key6_1 : Row := [5;5;11].
Theorem site_6_1 : member (Wins off 10) rightRow6 /\ member (Wins lit 10) key6_1 /\ Reorder rightRow6 key6_1.
Proof. exact (siteCheck 10 rightRow6 key6_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem miss_6 : copies 3 leftRow6=1 /\ copies 3 rightRow6=0 /\ ~ Reorder leftRow6 rightRow6.
Proof. exact (differenceCheck leftRow6 rightRow6 3 1 0 eq_refl eq_refl eq_refl). Qed.
Definition leftRow7 : Row := [3;9;9].
Definition key7_0 : Row := [3;9;9].
Theorem site_7_0 : member (Wins off 10) leftRow7 /\ member (Wins lit 10) key7_0 /\ Reorder leftRow7 key7_0.
Proof. exact (siteCheck 10 leftRow7 key7_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rightRow7 : Row := [9;3;9].
Definition key7_1 : Row := [3;9;9].
Theorem site_7_1 : member (Wins off 10) rightRow7 /\ member (Wins lit 10) key7_1 /\ Reorder rightRow7 key7_1.
Proof. exact (siteCheck 10 rightRow7 key7_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition direct7 (i : nat) := nth i [9;10;11;0;1;2;3;4;5;6;7;8;12;13;14;15;16;17;18;19;20] 0.
Definition inverse7 (i : nat) := nth i [3;4;5;6;7;8;9;10;11;0;1;2;12;13;14;15;16;17;18;19;20] 0.
Theorem match_7 : Reorder leftRow7 rightRow7.
Proof. exact (equalCheck 10 leftRow7 rightRow7 (proj1 site_7_0) (proj1 site_7_1) eq_refl). Qed.
Theorem move_7 : Carries 21 10 leftRow7 rightRow7 direct7 inverse7 /\ Carries 21 10 rightRow7 leftRow7 inverse7 direct7.
Proof. exact (mapCheck 21 10 leftRow7 rightRow7 direct7 inverse7 eq_refl eq_refl). Qed.
Definition leftRow8 : Row := [3;3;3;3;5].
Definition key8_0 : Row := [3;3;3;3;5].
Theorem site_8_0 : member (Wins off 8) leftRow8 /\ member (Wins lit 8) key8_0 /\ Reorder leftRow8 key8_0.
Proof. exact (siteCheck 8 leftRow8 key8_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rightRow8 : Row := [5;3;3;3;3].
Definition key8_1 : Row := [3;3;3;3;5].
Theorem site_8_1 : member (Wins off 8) rightRow8 /\ member (Wins lit 8) key8_1 /\ Reorder rightRow8 key8_1.
Proof. exact (siteCheck 8 rightRow8 key8_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition direct8 (i : nat) := nth i [5;6;7;8;9;10;11;12;13;14;15;16;0;1;2;3;4] 0.
Definition inverse8 (i : nat) := nth i [12;13;14;15;16;0;1;2;3;4;5;6;7;8;9;10;11] 0.
Theorem match_8 : Reorder leftRow8 rightRow8.
Proof. exact (equalCheck 8 leftRow8 rightRow8 (proj1 site_8_0) (proj1 site_8_1) eq_refl). Qed.
Theorem move_8 : Carries 17 8 leftRow8 rightRow8 direct8 inverse8 /\ Carries 17 8 rightRow8 leftRow8 inverse8 direct8.
Proof. exact (mapCheck 17 8 leftRow8 rightRow8 direct8 inverse8 eq_refl eq_refl). Qed.
