(* The profile's two PMA entries from the generated register initializer.
   k03_compile.py compares this literal to the translated write. *)
Require Import SailStdpp.Base.
From Riscv Require Import rv64d_types rv64d.
Import ListNotations.
Open Scope Z.

Definition k03_regions : list PMA_Region :=
     [{| PMA_Region_base := ('b"0000000000000000000000000000000000000010000000000000000000000000");
         PMA_Region_size := ('b"0000000000000000000000000000000000000000000000001100000000000000");
         PMA_Region_attributes :=
           {| PMA_mem_type := IOMemory;
              PMA_cacheable := false;
              PMA_coherent := true;
              PMA_executable := false;
              PMA_readable := true;
              PMA_writable := true;
              PMA_read_idempotent := false;
              PMA_write_idempotent := false;
              PMA_misaligned_exceptions :=
                {| PMAMisalignedExceptions_load_store := None;
                   PMAMisalignedExceptions_vector := None;
                   PMAMisalignedExceptions_amo := AccessFault;
                   PMAMisalignedExceptions_lrsc := AccessFault |};
              PMA_atomic_support := AMONone;
              PMA_reservability := RsrvNone;
              PMA_supports_cbo_zero := false;
              PMA_supports_pte_read := false;
              PMA_supports_pte_write := false;
              PMA_misaligned_atomicity_granule_size_exp := 0;
              PMA_vector_misaligned_atomicity_granule_size_exp := 0 |};
         PMA_Region_include_in_device_tree := false |};
     {| PMA_Region_base := ('b"0000000000000000000000000000000010000000000000000000000000000000");
        PMA_Region_size := ('b"0000000000000000000000000000000000001000000000000000000000000000");
        PMA_Region_attributes :=
          {| PMA_mem_type := MainMemory;
             PMA_cacheable := true;
             PMA_coherent := true;
             PMA_executable := true;
             PMA_readable := true;
             PMA_writable := true;
             PMA_read_idempotent := true;
             PMA_write_idempotent := true;
             PMA_misaligned_exceptions :=
               {| PMAMisalignedExceptions_load_store := None;
                  PMAMisalignedExceptions_vector := None;
                  PMAMisalignedExceptions_amo := AccessFault;
                  PMAMisalignedExceptions_lrsc := AccessFault |};
             PMA_atomic_support := AMONone;
             PMA_reservability := RsrvNone;
             PMA_supports_cbo_zero := false;
             PMA_supports_pte_read := false;
             PMA_supports_pte_write := false;
             PMA_misaligned_atomicity_granule_size_exp := 0;
             PMA_vector_misaligned_atomicity_granule_size_exp := 0 |};
        PMA_Region_include_in_device_tree := true |}].

(* Check the actual effect tree. Only reads of the configured PMA register
   may precede the return. No unobserved choices, errors or writes. *)
Inductive config_returns_true : nat -> M bool -> Prop :=
| valid_return : config_returns_true O (returnM true)
| region_read n (k : list PMA_Region -> M bool) :
    config_returns_true n (k k03_regions) ->
    config_returns_true (S n) (Interface.Next (Interface.RegRead pma_regions None) k).

Theorem k03_config_valid : config_returns_true 3%nat (config_is_valid tt).
Proof.
  do 3 apply region_read.
  apply valid_return.
Qed.

Print Assumptions config_is_valid.
Print Assumptions k03_config_valid.
Print Assumptions try_step.
