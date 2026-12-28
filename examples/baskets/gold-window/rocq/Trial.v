From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve Race.
Import ListNotations.
Open Scope Z_scope.

Theorem first : display 1000 3=(1,-125).
Proof. vm_compute;reflexivity. Qed.
Theorem repeat_one : display 1000 4184=(1,-125).
Proof. vm_compute;reflexivity. Qed.
Theorem no_points : points 4184=0%nat.
Proof. vm_compute;reflexivity. Qed.
Theorem occupied_first : display 1000 151=(4,61).
Proof. vm_compute;reflexivity. Qed.
Theorem occupied_again : display 1000 4332=(4,61).
Proof. vm_compute;reflexivity. Qed.
Theorem different : points 151=12%nat /\ points 4332=18%nat.
Proof. vm_compute;now split. Qed.
Theorem equal_first : display 1000 268=(2,201).
Proof. vm_compute;reflexivity. Qed.
Theorem equal_again : display 1000 4449=(2,201).
Proof. vm_compute;reflexivity. Qed.
Theorem same_size : points 268=12%nat /\ points 4449=12%nat.
Proof. vm_compute;now split. Qed.
Theorem apart : unscaled 268 4449=false.
Proof. vm_compute;reflexivity. Qed.
Theorem original : display 1000 3025=(3,-317).
Proof. vm_compute;reflexivity. Qed.
Theorem hidden : display 1000 20736=(3,-317).
Proof. vm_compute;reflexivity. Qed.
Theorem shells : rows 3025=[55] /\ rows 20736=[144].
Proof. vm_compute;now split. Qed.
Theorem share_one : unscaled 3844 10609=false.
Proof. vm_compute;reflexivity. Qed.
Theorem empty_prime : points 17=0%nat.
Proof. vm_compute;reflexivity. Qed.
