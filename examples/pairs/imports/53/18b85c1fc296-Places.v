(* The two size families share seven fixed roles and a path of k+1
   positions. A path of one vertex already gives the eight-label case. *)
From Stdlib Require Import Arith List Lia Peano_dec Bool.
Require Import Neighbour Names SevenRoles.
Import ListNotations.
Definition ix n := {i:nat | i<n}.
Definition num {n} (i:ix n) := proj1_sig i.
Lemma inside {n} (i:ix n) : num i<n.
Proof. exact (proj2_sig i). Qed.
Lemma ext {n} (a b:ix n) : num a=num b -> a=b.
Proof.
  destruct a as [i I],b as [j J];cbn;intro E;subst.
  now rewrite (le_unique _ _ I J).
Qed.
Definition head n : ix (S n) := exist _ 0 (Nat.lt_0_succ _).
Definition top n : ix (S n) := exist _ n (Nat.lt_succ_diag_r _).
Definition shift {n} (v:ix n) : ix (S n) :=
    exist _ (S (num v)) (proj1 (Nat.succ_lt_mono _ _) (inside v)).
Fixpoint indices n : list (ix n) :=
  match n with O=>[]|S m=>head m::map shift (indices m) end.
Lemma count n : length (indices n)=n.
Proof. induction n;[easy|]. cbn [indices length];now rewrite length_map,IHn. Qed.
Lemma unique n : NoDup (indices n).
Proof.
  induction n;[constructor|]. cbn [indices];constructor.
  - rewrite in_map_iff;intros [z [E _]]. discriminate (f_equal num E).
  - apply nodup_image;[|exact IHn]. intros x y T;apply ext.
    apply (f_equal num) in T;cbn in T;now injection T.
Qed.
Lemma listed n (v:ix n) : In v (indices n).
Proof.
  induction n as [|n I].
  - pose proof (inside v);lia.
  - cbn [indices]. destruct (Nat.eq_dec (num v) 0) as [E|N].
    + left;apply ext;exact (eq_sym E).
    + right;apply in_map_iff.
      pose proof (inside v) as B. exists (exist (fun i=>i<n) (num v-1) ltac:(cbn;lia):ix n).
      split;[apply ext;cbn;lia|apply I].
Qed.

Definition labelset k := (role+ix (S k))%type.
Definition room k (a:role) : labelset k := inl a.
Definition lane {k} (v:ix (S k)) : labelset k := inr v.
Definition house (k:nat) : Labels.
Proof.
  refine {| V:=labelset k; eqV:=_; names:=map (room k) positions++map lane (indices (S k)) |}.
  - intros [a|i] [b|j].
    + destruct (eqRole a b);[left|right];congruence.
    + right;discriminate.
    + right;discriminate.
    + destruct (Nat.eq_dec (num i) (num j)) as [E|N].
      * left;now rewrite (ext _ _ E).
      * right;intro E;injection E;congruence.
  - apply NoDup_app.
    + apply nodup_image;[unfold room;intros;congruence|exact (once Seven)].
    + apply nodup_image;[unfold lane;intros;congruence|apply unique].
    + intros x A B. rewrite in_map_iff in A,B.
      destruct A as [a [<- _]],B as [b [U _]];discriminate.
  - intros [a|j];rewrite in_app_iff.
    + left;apply (in_map (room k)),(every Seven).
    + right;apply (in_map lane),listed.
Defined.
Lemma size k : length (names (house k))=8+k.
Proof.
  change (length (map (room k) positions++map lane (indices (S k)))=8+k).
  rewrite length_app,!length_map,count;reflexivity.
Qed.

Lemma squash {A:Type} (l:list A) (g:A->bool) :
   (forall x,In x l->g x=false) -> filter g l=[].
Proof.
  intro F. induction l;[reflexivity|].
  cbn;rewrite (F a (or_introl eq_refl));apply IHl;intros;apply F;now right.
Qed.
Lemma nodup_len {A:Type} (l r:list A) :
    NoDup l -> NoDup r -> (forall x,In x l <-> In x r) -> length l=length r.
Proof.
  intros P Q W;apply Nat.le_antisymm;apply NoDup_incl_length;try assumption;
    intros x H;apply W,H.
Qed.
