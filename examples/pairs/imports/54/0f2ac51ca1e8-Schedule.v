(* An explicit sequence of 31 shared pairs and two choices for the last one.
   The independent arithmetic checks compare the signs to the fixed integer. *)
From Stdlib Require Import ZArith Arith Lia List Bool.
Require Import Rounding TwoSigns TwoDigits.
Import ListNotations.
Open Scope Z_scope.
Definition Pair := (Z*Z*bool)%type.
Definition original := 12000000.
Definition middle := 12582816.
Definition last := 12582825.

Definition prefix : list Pair :=
   [(114, 56, false);
   (164, 106, true);
   (214, 156, false);
   (272, 205, true);
   (359, 263, false);
   (489, 350, true);
   (676, 477, false);
   (960, 666, false);
   (1381, 949, false);
   (2012, 1370, false);
   (2955, 2001, true);
   (4363, 2942, true);
   (6475, 4350, false);
   (9640, 6462, false);
   (14386, 9626, true);
   (21500, 14371, true);
   (32168, 21483, false);
   (48169, 32153, true);
   (72166, 48153, true);
   (108158, 72148, false);
   (162143, 108140, false);
   (243117, 162123, true);
   (364578, 243099, false);
   (546763, 364558, false);
   (820040, 546743, false);
   (1229952, 820020, true);
   (1844819, 1229931, false);
   (2767116, 1844798, true);
   (4150558, 2767093, false);
   (6225718, 4150535, true);
   (9338454, 6225695, true)].
Definition revised := prefix ++ [(last,8388609,false)].
Definition earlier := prefix ++ [(middle,8388603,false)].

Definition separate : list Z :=
  [64;116;168;219;282;375;512;715;1019;1472;2146;3156;4667;6932;10326;15416;23047;34489;51650;77388;115994;173899;260755;391036;586452;879575;1319256;1978776;2968052;4451961;6677823;10016613].

Fixpoint marks (S:list Pair) :=
  match S with [] => [] | (_,j,_)::tail => j::(j+1)::marks tail end.
Definition matches (x:Z) (t:Pair) :=
  let '(_,j,b):=t in Z.testbit x j=b /\ Z.testbit x (j+1)=negb b.
Definition reported x S := Forall (matches x) S.
Fixpoint route (d endAt m:Z) (S:list Pair) :=
  match S with
  | [] => endAt <? m
  | (n,j,_)::tail => (m<=?n) && (bandLo n<=?j) && (j+2<=?bandHi m) &&
      (j+3<=?d) && route d endAt (n+1) tail
  end.

Lemma count_marks S : length (marks S)=(2*length S)%nat.
Proof. induction S as [|[[n j] b] S ih]; cbn [marks length];lia. Qed.

Theorem scheduled S d endAt start x (ok:route d endAt start S=true)
    (bits:reported x S) :
    fits (marks S) d /\ forall m, start<=m<=endAt -> mixed x m (marks S).
Proof.
  revert start ok. induction S as [|[[n j] b] S ih];intros start ok.
  - cbn [route] in ok. apply Z.ltb_lt in ok. split.
    + intros i mem;inversion mem.
    + intros;exfalso;lia.
  - cbn [route] in ok. repeat rewrite andb_true_iff in ok.
    destruct ok as [[[[low left] right] price] tail].
    apply Z.leb_le in low,left,right,price.
    inversion bits as [|p rest test more];subst. cbn [matches] in test.
    destruct test as [one two]. destruct (ih more _ tail) as [inside good].
    split.
    + intros i mem. cbn [marks In] in mem.
      destruct mem as [same|[same|seen]]; [lia|lia|apply inside;assumption].
    + intros m range c. destruct (Z_le_gt_dec m n) as [early|later].
      * pose proof (low_moves m n early). pose proof (high_moves start m ltac:(lia)).
        destruct (Bool.bool_dec b c) as [eq|diff].
        -- exists j. split;[left;reflexivity|]. split;[lia|congruence].
        -- exists (j+1). split;[right;left;reflexivity|]. split;[lia|].
           destruct b,c;cbn in two;congruence.
      * destruct (good m ltac:(lia) c) as [i [mem rest]].
        exists i. split;[right;right;assumption|assumption].
Qed.

Fixpoint apart bound floor (widths:list Z) :=
  match widths with
  | [] => true
  | m::rest => (64<=?m) && (m<=?bound) && (floor<=?bandLo m) &&
      (bandLo m<?bandHi m) && apart bound (bandHi m) rest
  end.

Lemma split_list (D:list Z) (k:Z) :
  length D=(length (filter (fun j=>(j<?k)%Z) D)+length (filter (fun j=>(k<=?j)%Z) D))%nat.
Proof.
  induction D as [|x xs ih]; [reflexivity|]. cbn [filter].
  destruct (x<?k) eqn:left; destruct (k<=?x) eqn:right;
    try apply Z.ltb_lt in left;try apply Z.ltb_ge in left;
    try apply Z.leb_le in right;try apply Z.leb_gt in right;cbn [length];lia.
Qed.

Lemma need_two i j (A:list Z) (one:In i A) (two:In j A) (ne:i<>j) :
  (2<=length A)%nat.
Proof.
  destruct A as [|a [|b tail]];cbn in *;[contradiction|intuition congruence|lia].
Qed.

Theorem disjoint_count widths bound floor x D (ok:apart bound floor widths=true)
    (read:forall m, 64<=m<=bound -> floor<=bandLo m -> mixed x m D) :
    (2*length widths<=length D)%nat.
Proof.
  revert D floor ok read. induction widths as [|m tail ih];intros D floor ok read.
  - cbn [length];lia.
  - cbn [apart] in ok. repeat rewrite andb_true_iff in ok.
    destruct ok as [[[[low cap] start] room] more].
    apply Z.leb_le in low,cap,start. apply Z.ltb_lt in room.
    destruct (read m ltac:(lia) start true) as [i [ip [ii it]]].
    destruct (read m ltac:(lia) start false) as [j [jp [jj jf]]].
    assert (two:(2<=length (filter (fun x=>(x<?bandHi m)%Z) D))%nat).
    { apply (need_two i j);[apply filter_In|apply filter_In|intro;subst;congruence];
        split;try assumption; apply Z.ltb_lt;lia. }
    assert (rest:(2*length tail <= length (filter (fun x=>(bandHi m<=?x)%Z) D))%nat).
    { apply (ih _ _ more). intros w range step c.
      destruct (read w range ltac:(lia) c) as [a [mem [valid color]]].
      exists a. split;[apply filter_In;split;[assumption|apply Z.leb_le;lia]|auto]. }
    pose proof (split_list D (bandHi m)). cbn [length]. lia.
Qed.

Theorem checked_routes :
    route oldDepth middle 64 earlier=true /\ route precision last 64 revised=true /\
    apart original 0 separate=true /\ length separate=32%nat /\ length revised=32%nat.
Proof. vm_compute. auto 6. Qed.

Theorem minimum x D (works:forall m,64<=m<=original -> mixed x m D) :
    (64<=length D)%nat.
Proof.
  destruct checked_routes as [_ [_ [checked [count _]]]].
  pose proof (disjoint_count separate original 0 x D checked (fun m range _=>works m range)) as cost.
  rewrite count in cost;exact cost.
Qed.
