From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Entry.
Theorem user_mode_required : forall p, actual_second_privilege machine_return p = Some User.
Proof.
  intro p. destruct p; vm_compute; reflexivity.
Qed.
Print Assumptions user_mode_required.
Check user_mode_required.
