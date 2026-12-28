From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave Echo Double Plate Rays Fine Lower.
Import ListNotations.
Open Scope Z_scope.

Theorem insufficient :~Works 16.
Proof. rewrite Rays.minimum;lia. Qed.
Theorem sufficient :Works 17.
Proof. apply Rays.minimum;lia. Qed.
Theorem cost (m:Z):(forall i,m<=i->SafeThrough 4184 i)<->1538<=m.
Proof. apply threshold. Qed.
Theorem aliases :tag (2^16) 51 205=tag (2^16) 52 209.
Proof. vm_compute;reflexivity. Qed.
Theorem split :tag (2^17) 51 205<>tag (2^17) 52 209.
Proof. vm_compute;discriminate. Qed.
Theorem exact_minimum :SafeThrough 4184 963.
Proof. apply(proj1 Lower.minimum). Qed.
Theorem short :~SafeThrough 4184 962.
Proof. apply earlier;lia. Qed.
Theorem last :display 1537 1=display 1537 4182.
Proof. apply agree;apply last_failure. Qed.
Theorem stable :SafeThrough 4184 1538.
Proof. apply tail;lia. Qed.
