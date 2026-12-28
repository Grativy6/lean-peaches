From Stdlib Require Import Arith Bool Lia List Sorting.Permutation.
Import ListNotations.
Require Import BlindTables SecondPeak.

Definition ticket (v s odds:Row) (m stock h j top second g cap:nat) (ready:bool) : Prop :=
    Works v /\ high v=h /\ below v h=j /\ hits v h=top /\ hits v j=second /\ divisor v=g /\
    ReadScale v=m /\ GridRead v=m /\
    Origin (Partner m) s v /\ sameBag (Factors v) s /\ map (fun a=>2*a-1) s=odds /\
    Quote v=cap /\ (Serves v stock <-> ready=true).

Lemma showYes (v s odds:Row) (m stock h j top second g cap:nat) (ready:bool)
    (sc:timesAll (Partner m)=m)
    (len:(longEnough (Partner m) && longEnough s) = true)
    (side:(atLeast (length s) 3 && oddN (length s))=true)
    (env:bagTest v (Sheet true m s)=true)
    (hi:high v=h) (mid:below v h=j) (a:hits v h=top) (b:hits v j=second)
    (grid:divisor v=g) (raw:map (fun x=>2*x-1) s=odds)
    (d:Drawers (Partner m) s=cap) (k:atLeast 1 (total (Partner m))=true)
    (report:atLeast stock cap=ready) :
    ticket v s odds m stock h j top second g cap ready.
Proof.
  apply andb_true_iff in len,side. unfold atLeast in side,k,report. apply Nat.leb_le in k.
  destruct side as [lower odd]. apply Nat.leb_le in lower.
  assert (o:Origin (Partner m) s v).
  { split;[apply valid_rows;tauto|]. rewrite sc. apply equality_law,env. }
  assert (w:Works v) by (exists (Partner m),s;exact o).
  destruct (necessity_law _ _ _ o) as [r p]. unfold RunNames.eqN in r.
  assert (q:Quote v=cap).
  { rewrite <-d. symmetry. exact (proj2 (proj2 (floor_law _ _ _ o)) k). }
  assert (e:GridRead v=m).
  { assert (f:Admits (timesAll (Partner m)) s v).
    { split;[exact (proj2 (width_law _ _ (proj1 o)))|].
      split;[change (0<length s);lia|exact (proj2 o)]. }
    exact (eq_trans (second_law _ _ _ f) sc). }
  unfold ticket. split;[exact w|]. split;[exact hi|]. split;[exact mid|]. split;[exact a|].
  split;[exact b|]. split;[exact grid|]. split;[exact (eq_trans (eq_sym r) sc)|].
  split;[exact e|]. split;[exact o|]. split;[apply Permutation_sym,p|].
  split;[exact raw|]. split;[exact q|].
  rewrite <- report,Nat.leb_le,<-q. exact (budget_law _ _ w).
Qed.

Lemma showNo (v:Row) (h:Confirm v=false) : ~ Works v.
Proof. apply no_law,h. Qed.
Definition mail0 : Row := [16;16;16;16;16;16].
Definition factors0 : Row := [2;2;2].
Definition odd0 : Row := [3;3;3].
Theorem case_0 : ticket mail0 factors0 odd0 8 17 16 0 6 0 16 23 false.
Proof. exact (showYes mail0 factors0 odd0 8 17 16 0 6 0 16 23 false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail1 : Row := [16;16;16;16;16;16].
Definition factors1 : Row := [2;2;2].
Definition odd1 : Row := [3;3;3].
Theorem case_1 : ticket mail1 factors1 odd1 8 23 16 0 6 0 16 23 true.
Proof. exact (showYes mail1 factors1 odd1 8 23 16 0 6 0 16 23 true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail2 : Row := [4;4;4;4;4;4;22;22;22;22;40;40;40;40;54;54;54;54;64;64;64;64;70;70;70;70;72;72].
Definition factors2 : Row := [2;2;2;11;11].
Definition odd2 : Row := [3;3;3;21;21].
Theorem case_2 : ticket mail2 factors2 odd2 2 53 72 70 2 4 2 53 true.
Proof. exact (showYes mail2 factors2 odd2 2 53 72 70 2 4 2 53 true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail3 : Row := [6;6;6;6;10;10;10;10;12;12;12;12;16;16;30;30;42;42;52;52;60;60;66;66;70;70;72;72].
Definition factors3 : Row := [6;6;16].
Definition odd3 : Row := [11;11;31].
Theorem case_3 : ticket mail3 factors3 odd3 1 53 72 70 2 2 2 53 true.
Proof. exact (showYes mail3 factors3 odd3 1 53 72 70 2 2 2 53 true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail4 : Row := [16;16;88;88;88;88;160;160;160;160;216;216;216;216;256;256;256;256;280;280;280;280;288;288].
Definition factors4 : Row := [2;11;11].
Definition odd4 : Row := [3;21;21].
Theorem case_4 : ticket mail4 factors4 odd4 8 51 288 280 2 4 8 59 false.
Proof. exact (showYes mail4 factors4 odd4 8 51 288 280 2 4 8 59 false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail5 : Row := [16;16;16;16;24;24;24;24;64;64;120;120;168;168;208;208;240;240;264;264;280;280;288;288].
Definition factors5 : Row := [4;4;16].
Definition odd5 : Row := [7;7;31].
Theorem case_5 : ticket mail5 factors5 odd5 4 51 288 280 2 2 8 51 true.
Proof. exact (showYes mail5 factors5 odd5 4 51 288 280 2 2 8 51 true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail6 : Row := [2;2;3;3;4;4;4;6;6].
Definition factors6 : Row := [2;3;4].
Definition odd6 : Row := [3;5;7].
Theorem case_6 : ticket mail6 factors6 odd6 1 14 6 4 2 3 1 15 false.
Proof. exact (showYes mail6 factors6 odd6 1 14 6 4 2 3 1 15 false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail7 : Row := [2;2;2;2;3;3;4;4;4;5;5;6;6;8;8;9].
Definition factors7 : Row := [2;2;3;4;5].
Definition odd7 : Row := [3;3;5;7;9].
Theorem case_7 : ticket mail7 factors7 odd7 1 30 9 8 1 2 1 27 true.
Proof. exact (showYes mail7 factors7 odd7 1 30 9 8 1 2 1 27 true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail8 : Row := [3;3;3;3;3;3;4;4;4].
Definition factors8 : Row := [3;3;3].
Definition odd8 : Row := [5;5;5].
Theorem case_8 : ticket mail8 factors8 odd8 1 16 4 3 3 6 1 15 true.
Proof. exact (showYes mail8 factors8 odd8 1 16 4 3 3 6 1 15 true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail9 : Row := [2;2;2;2;2;2].
Definition factors9 : Row := [2;2;2].
Definition odd9 : Row := [3;3;3].
Theorem case_9 : ticket mail9 factors9 odd9 1 8 2 0 6 0 2 9 false.
Proof. exact (showYes mail9 factors9 odd9 1 8 2 0 6 0 2 9 false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail10 : Row := [32;32;32;32;32;32].
Definition factors10 : Row := [2;2;2].
Definition odd10 : Row := [3;3;3].
Theorem case_10 : ticket mail10 factors10 odd10 16 17 32 0 6 0 32 39 false.
Proof. exact (showYes mail10 factors10 odd10 16 17 32 0 6 0 32 39 false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail11 : Row := [8;8;8;8;8;8].
Definition factors11 : Row := [2;2;2].
Definition odd11 : Row := [3;3;3].
Theorem case_11 : ticket mail11 factors11 odd11 4 17 8 0 6 0 8 15 true.
Proof. exact (showYes mail11 factors11 odd11 4 17 8 0 6 0 8 15 true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail12 : Row := [4;2;6;3;4;2;3;6;4].
Definition factors12 : Row := [2;3;4].
Definition odd12 : Row := [3;5;7].
Theorem case_12 : ticket mail12 factors12 odd12 1 18 6 4 2 3 1 15 true.
Proof. exact (showYes mail12 factors12 odd12 1 18 6 4 2 3 1 15 true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition mail13 : Row := [16;16;16;16;16;15].
Theorem case_13 : ~ Works mail13.
Proof. exact (showNo mail13 eq_refl). Qed.
Definition mail14 : Row := [16;16;16;16;16].
Theorem case_14 : ~ Works mail14.
Proof. exact (showNo mail14 eq_refl). Qed.
Definition mail15 : Row := [17;17;17;17;17;17].
Theorem case_15 : ~ Works mail15.
Proof. exact (showNo mail15 eq_refl). Qed.
Definition mail16 : Row := [16;16;16;16;16;16;16;16].
Theorem case_16 : ~ Works mail16.
Proof. exact (showNo mail16 eq_refl). Qed.
Definition mail17 : Row := [].
Theorem case_17 : ~ Works mail17.
Proof. exact (showNo mail17 eq_refl). Qed.
Definition mail18 : Row := [1;2;3;4;5;6].
Theorem case_18 : ~ Works mail18.
Proof. exact (showNo mail18 eq_refl). Qed.
