From Stdlib Require Import Arith List Lia Permutation.
Require Import Meter Orbit.

Definition Menu:=nat->Prop.
Definition live(menu:Menu):=exists s,menu s.
Definition Portable N K(menu:Menu):=
 exists (label:nat->nat) (read:nat->list nat->nat->nat),
 Fits N K label /\ forall s,menu s->forall i,i<N->forall xs,
 Permutation xs(tape N s i)->read s xs(label i)=i.
Definition bound N K(menu:Menu):=forall s,menu s->width N s<=K.
Definition pair(s:nat):=s=3 \/ s=4.

Theorem lower N K menu (pos:0<N)(works:Portable N K menu):bound N K menu.
Proof.
 intros s use;destruct works as[label[read[range good]]].
 destruct(parts _ s pos)as[lo[cap _]].
 assert(snap:CanDecode N(width N s)K).
 { exists label,(fun q k=>read s(tape N s(width N s*q))k).
   split;[exact range|]. intros i hi. apply good;try assumption.
   assert(same:tape N s(width N s*(i/width N s))=tape N s i).
   { apply(oneCycle _ _ _ _ pos).
     rewrite(Nat.mul_comm(width N s)),Nat.div_mul;lia. }
   rewrite same;apply Permutation_refl. }
 apply(labels_iff _ _ _ lo)in snap;lia.
Qed.

Definition restore N K s xs z:=
 let first:=width N s*unpack N s xs in first+(z+K-first mod K)mod K.
Theorem wrap x K j (lt:j<K):
 ((x+j)mod K+K-x mod K)mod K=j.
Proof.
 assert(pos:K<>0)by lia.
 pose proof(Nat.div_mod x K pos).
 pose proof(Nat.div_mod (x+j)K pos).
 pose proof(Nat.mod_upper_bound x K pos).
 pose proof(Nat.mod_upper_bound(x+j)K pos).
 assert(le:(x+j)/K<=x/K+1).
 { destruct(Nat.le_gt_cases ((x+j)/K)(x/K+1));[assumption|].
   pose proof(Nat.mul_le_mono_l (x/K+2)((x+j)/K)K ltac:(lia))as more.
   rewrite Nat.mul_add_distr_l in more;lia. }
 pose proof(Nat.mul_le_mono_l _ _ K le)as still.
 rewrite Nat.mul_add_distr_l,Nat.mul_1_r in still.
 symmetry. apply(Nat.mod_unique _ _ (x/K+1-(x+j)/K)).
 - assumption.
 - rewrite Nat.mul_sub_distr_l,Nat.mul_add_distr_l,Nat.mul_1_r;lia.
Qed.

Theorem recover N K s i xs(pos:0<N)(ok:width N s<=K)
 (perm:Permutation xs(tape N s i)):restore N K s xs(i mod K)=i.
Proof.
 destruct(parts _ s pos)as[lo _].
 unfold restore;rewrite(shuffled _ _ _ _ pos perm).
 set(g:=width N s)in *.
 pose proof(Nat.div_mod i g ltac:(lia))as e.
 pose proof(Nat.mod_upper_bound i g ltac:(lia))as h.
 pose proof(wrap (g*(i/g)) K (i mod g) ltac:(lia))as r.
 rewrite <-e in r. rewrite r. lia.
Qed.

Theorem minimum N K menu (pos:0<N)(has:live menu):
 Portable N K menu<->bound N K menu.
Proof.
 split;[apply lower;exact pos|]. intro cap.
 destruct has as[s use].
 pose proof(cap s use)as sz. destruct(parts _ s pos)as[lo _].
 exists(fun i=>i mod K),(restore N K). split.
 - intros i _;apply Nat.mod_upper_bound;lia.
 - intros r hr i _ xs perm;exact(recover _ _ _ _ _ pos(cap r hr)perm).
Qed.
Theorem exampleCost K:Portable 12 K pair<->4<=K.
Proof.
 rewrite(minimum 12 K pair ltac:(lia)ltac:(unfold live,pair;exists 3;auto)).
 split;[intro h;exact(h 4(or_intror eq_refl))|].
 intros k s [-> | ->];[change (3<=K);lia|exact k].
Qed.
