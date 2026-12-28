From Stdlib Require Import List Bool NArith PeanoNat Lia.
Require Import Layouts ThreeMarks PrivateLabels Petals Sunflower Candidates.
Import ListNotations.
Open Scope N_scope.



Definition rows (t:Code) := filter (fun x=>subset (snd t) x && subset x (fst t)) designs.
Definition inspect (n:nat) (t:Code) :=
  let xs:=rows t in
  Nat.eqb (length xs) n && N.eqb (pool xs) (fst t) && Nat.eqb (weight (fst t)) (n+4) &&
  Nat.eqb (weight (snd t)) 4 && containsWinner (fst t) &&
  forallb (fun ys=>covered (pool ys)) (drops xs).

Theorem pass4_law : forallb (inspect 4) quartets=true.
Proof. vm_compute. reflexivity. Qed.
Theorem pass5_law : forallb (inspect 5) quintets=true.
Proof. vm_compute. reflexivity. Qed.

Definition multiplicity (u:N) := length (filter (fun t=>N.eqb (fst t) u) quartets).
Definition countBy (k:nat) := length (filter (fun u=>Nat.eqb (multiplicity u) k) grid).
Definition sameCode (s t:Code) := N.eqb (fst s) (fst t) && N.eqb (snd s) (snd t).
Fixpoint uniq (l:list Code) := match l with
  | [] => true
  | t::ts => negb (existsb (sameCode t) ts) && uniq ts
  end.
Theorem nodup_law (l:list Code) : uniq l=true -> NoDup l.
Proof.
  induction l as [|t ts ih]. intros. constructor.
  cbn [uniq]. intros h. apply andb_true_iff in h. destruct h as [x y]. constructor.
  - intros k. assert (e:existsb (sameCode t) ts=true).
    { apply existsb_exists. exists t. split. exact k. unfold sameCode. rewrite !N.eqb_refl. reflexivity. }
    rewrite e in x. discriminate.
  - apply ih,y.
Qed.

Theorem totals_law :
    NoDup quartets /\ NoDup quintets /\ length quartets=96%nat /\ length quintets=2%nat /\
    quintets=[(511,106);(895,106)].
Proof. repeat apply conj;try apply nodup_law;vm_compute;reflexivity. Qed.

Theorem split_law :
    countBy 5=16%nat /\ countBy 1=16%nat /\ forallb (fun u=>
      let n:=multiplicity u in Nat.eqb n 0 || Nat.eqb n 1 || Nat.eqb n 5) grid=true.
Proof. vm_compute. repeat split;reflexivity. Qed.

Theorem both_law :
    map rows quintets=[[107;110;122;234;362];[107;110;122;362;618]] /\
    map snd (filter (fun t=>N.eqb (fst t) 447) quartets)=[43;46;58;170;298].
Proof. vm_compute. split;reflexivity. Qed.
