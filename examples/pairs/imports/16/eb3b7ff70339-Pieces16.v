(* A four-question block pays for one difference and an eight-question
   block pays for two. The last two schedules have no such decomposition. *)
From Stdlib Require Import List Arith Bool Lia Permutation.
Require Import CutMenus Covers16.
Import ListNotations.
Open Scope bool_scope.

Definition outposts := filter spare (seq 0 66).
Definition a4 := [1;16;49;64].
Definition b4 := [1;16;49;33].
Definition c4 := [64;49;16;32].
Definition base8 := [1;64;16;16;49;49].
Definition tip x := if x<?32 then 32 else 33.
Definition eight x := base8++[tip x;x].
Definition relay := [16;16;16;48;49;49;49;49;1;1;64;64;32;33;31;50].
Definition mirror := [49;49;49;17;16;16;16;16;1;1;64;64;33;32;34;15].
Definition times n (q:list nat) := concat (repeat q n).
Definition clean i j k := times i a4 ++ times j b4 ++ times k c4.
Definition pieces i j k zs := clean i j k ++ flat_map eight zs.
Definition usable (zs:list nat) := forall x,In x zs -> In x outposts.
Definition regular i j k zs := usable zs /\ i+j+k+2*length zs=4.
Definition listed xs :=
 (exists i j k zs,regular i j k zs /\ Permutation xs (pieces i j k zs)) \/
 Permutation xs relay \/ Permutation xs mirror.

Lemma outpost x : In x outposts <-> spare x=true.
Proof.
  unfold outposts. rewrite filter_In,in_seq. split;[tauto|].
  intro h. split;[|assumption]. unfold spare,loX,hiX in h.
  rewrite !Bool.orb_true_iff,!Bool.andb_true_iff,!Nat.ltb_lt,!Nat.leb_le in h. lia.
Qed.

Definition validRate f :=
  (1<=?bill f a4) && (1<=?bill f b4) && (1<=?bill f c4) &&
  (4<=?bill f relay) && (4<=?bill f mirror) &&
  (let a:=bill f base8 in if 2<=?a then true else
     forallb (fun x=>2<=?a+(f (tip x)+f x)) outposts).
Definition packed i j :=
  forallb (fun b=>forallb (fun c=>validRate (weight i b j c)) cuts) cuts.

Lemma checked : packed A B && packed A C && packed B C=true.
Proof. vm_compute;reflexivity. Qed.
