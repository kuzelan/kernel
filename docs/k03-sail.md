# K0.3 Sail configuration and correspondence gaps

[One-instruction requirement](../evidence/K0.3.md) · [Profile and ISA editions](k02-profile.md#specification-baseline)

This page follows one call to `try_step(0, false)` from Sail to the definitions checked by Rocq. The [maintainer’s K0.3 decision](../evidence/K0.3.md#maintainer-decision) covers the linked ADDI in this translated and repaired model under the stated premises. Translation and source correspondence remain trusted. All 16 [target checks](k02-profile.md#target-qualification-checklist) remain open.

## Reproduce the configuration

The [offline installer](k03-tools.md#offline-rebuild) verifies the Sail RISC-V 0.17.1 archive at commit `23337e32c831e3cb569f5c3ffd7e3bfea1c62524`. The `rocq/upstream.tgz` in the table lives in the local input archive collection. The installed cache holds the extracted source template and generated configuration.

With the verified cache and Python 3.15.2, run from the candidate checkout to regenerate the JSON in a disposable directory and compare it with the installed copy.

```sh
(
  set -eu
  cache="$HOME/dev/kuzelan/kernel-k03-tools-v1/cache"
  src="$cache/rocq/sail-riscv-0.17.1"
  work=$(mktemp -d)
  shasum -a 256 "$src/config/config.json.in"
  python3 -I -B tools/k03_config.py "$src" > "$work/k03.json"
  shasum -a 256 "$work/k03.json"
  cmp "$work/k03.json" "$cache/model/full/config.json"
)
```

| SHA-256 | Input or output |
| --- | --- |
| `f0c4a6152501b4d8f889ac615411b3561277f8664546283d848a6c5db0230dcd` | Archive |
| `5bc2e10f2e124d2c6e2fb60f3cbec6499210e62985d13c638289c58b96da70f4` | Template |
| `2527418c748ee83ef06071a74e35d482e9538a395233bf74a577f53b82aa1875` | Complete JSON, 16,318 bytes |

The translation passes this JSON to Sail with `--config` for the full `model/riscv.sail_project`. The [generator](../tools/k03_config.py) checks only the template digest, fills its 21 distinct parameters directly, selects the profile and emits sorted JSON. Compare the final digest separately. The ordinary CMake RV64D configuration enables extra instructions and privileged ISA 1.13. The assembler target cannot select the Sail model.

The initial JSON (SHA-256 `3a53757097a328da7d96b00211076627d8b6658886cdbe02e05a82716e320c98`) used `num_triggers=0`. Sail 0.20.3 rejected `collect_info` at `model/extensions/Sdtrig/sdtrig_config_utils.sail:92` because `trigger_index` ranges from 0 to `num_triggers - 1` (`sdtrig_base_types.sail:157`). Set only `num_triggers=1` for a nonempty index type. Sdtrig stays disabled with an empty trigger list. The layout check is guarded by `Sdtrig.supported` (`model/postlude/validate_config.sail:1164–1173`). The disabled path still asserts that `written_trigger_index` is empty.

For `config_is_valid()` check all 16 conjuncts in `model/postlude/validate_config.sail` against the generated definitions. These include legal vector dimensions even when disabled, FS and VS both Off without F, vectors or S, the writable mask for `mcountinhibit` excluding bit 1, and executable coherent cacheable main memory for Ziccif. Both regions are page-aligned, ordered and bounded. CLINT fits the I/O region. The Sail fallback for `validate_event_selectors` returns true, with an empty selector list here. A JSON parse or successful translation does not prove this predicate.

## Reproduce the Rocq translation

The [offline installer](k03-tools.md#offline-rebuild) builds the patched Rocq plugin, generates the model and compiles it into the canonical cache. With that cache already installed, follow [the candidate replay](k03-tools.md#replay-the-candidate) to check the installed pins and run the proof trials in fresh copies.

The model and compiler have separate sources. The dynamically loaded Rocq plugin comes from Sail 0.20.3 at opam pin `3df54034910b31a1e00d948ee965b2e9603d68e0`. The local release archive `sail-0.20.3.tbz` has SHA-256 `0b223ed83f521ad87eaacd88186390fbaf0b944f63c6a04a3ebdf96a1ff5a60c`. The installer extracts its backend from the verified local opam cache.

The [translation driver](../tools/k03_generate.py) checks the local tool and source pins, applies the [naming patch](../proof/k03/sail.patch) to a fresh copy of the backend, then builds it with Dune. It replaces only the Rocq plugin in the private plugin directory, leaving the model, installed switch and handwritten support intact. It follows `model/CMakeLists.txt:382–405`, using a new absolute Z3 memo and the JSON above. It retains `--all-modules` and `--drocq-undef-axioms`. The `rv64d` filename prefix does not enable floating point.

### Why the generator differs

After correcting the empty index range, stock Sail rejected `written_trigger_index` at `extensions/Sdtrig/sdtrig_regs.sail:32`. In the compiler, `src/sail_coq_backend/pretty_print_coq.ml:4421` asks `src/lib/state.ml:113–125` to name a register type. That function lacks a tuple case. The patch assigns each option-of-pair register a distinct group key prefixed with `k03_pair_` and rejects an ordinary key with that prefix. It leaves the register and type passed to the printer intact.

The generated `rv64d_types.v` has 217 distinct register references in 26 groups. Only `written_event_index` and `written_trigger_index` use the new prefix. Their payloads are `option (Z * event_csr)` and `option (Z * tdata)`. Check their separate constructors, field types, lookups and updates at lines 18700–18701, 18730–18731, 19623–19624, 19786–19787 and 19816–19817. Sail ranges become integers here. Admissible states still need the stated bounds. Translation and the patch remain trusted.

The driver pins the rebuilt plugin and both generated files by SHA-256. The first clean generation in the historical setup took 538.76 s with a maximum RSS of 1,363,460,096 bytes. The generated files matched a diagnostic run using an existing solver memo. Sail flagged an unused parameter in `read_write_v2.sail:291` and five cases where the printer could not merge a type variable with a later argument (`zvk_utils.sail:39,47,55,63`, `sdtrig_control.sail:290`). Inspect the generated terms and check them separately with Rocq.

`axioms.txt` lists 83 explicit declarations in `rv64d.v`. They cover 67 floating-point operations, five legacy memory functions, two memory traces, one random input, four reservation functions, two terminal functions and two mnemonic functions. The actual physical read at line 24861 uses `sail_mem_read`. A declaration count cannot establish which assumptions a theorem depends on. Require Rocq's `Print Assumptions` for each claim, including library dependencies.

### Compile the generated model

The patched printer's output still needs six elaboration repairs for Rocq 9.1.1, a second trusted translation step. The offline installer compiles the repaired model and retains both source versions. Compare them in place after setup. The diff should report changes.

```sh
(
  set -eu
  cache="$HOME/dev/kuzelan/kernel-k03-tools-v1/cache"
  generated="$cache/model/full/rv64d.v"
  checked="$cache/checked/full/rv64d.v"
  shasum -a 256 "$generated" "$checked"
  diff -u "$generated" "$checked" || test "$?" = 1
)
```

[The compiler driver](../tools/k03_compile.py) checks the input pins, applies six repairs in `elaborate` and checks the resulting digest. Expect SHA-256 `a408addbf5eef2f46b6f1adf02ccd9e8e255c631a595f95d8e02ee572f8b9999` before and `f793ebe3e5caadb839562f32c7480f2a8ad2607ccfa0d651d02e94ab1fe46729` after. Inspect all 117 changed lines. Neither digest proves that the repairs preserve meaning.

| Lines in `rv64d.v` | Repair and relevance |
| --- | --- |
| 6345, 110469 | Carry the erased list element bound `m` through `indices_to_bits`. Supply 127 for trigger indices per `model/core/platform_config.sail:263–265`. Trigger layout checking is disabled here. |
| 6473 onwards | Replace 71 `tdiv_int` and 35 `tmod_int` occurrences by truncating `Z.quot` and `Z.rem`. The backend looks up `coq` where `model/prelude/prelude.sail:43–47` specifies `rocq`. **Fetch uses this repair.** At 39824–28 the virtual and physical alignment tests take the remainder of the unsigned address by the width. At B both give zero modulo four (108689, 40171). The aligned path returns a single part at 39854–65 and skips the division in `split_access`. |
| 6899–6908 | Give four lowest/highest bit searches the input width `n` from `model/core/arithmetic.sail:129–142`. The trigger searches are inactive. |
| 35365 | Bind `make_trigger_textra` in the instruction monad before `unwrap_value`, replacing a sum bind. This initializes a disabled trigger (`model/extensions/Sdtrig/sdtrig_types.sail:382`). The step starts after initialization. |
| 108985–86, 109066–67 | Supply the dependent byte widths 2 and 4 in `TriggerFetchInstr` and remove the ill-typed outer triple cast. Preserve both PC, instruction and width payloads from `model/postlude/step.sail:159,197`. **The base path passes the four-byte payload** to the trigger check, which returns `None` with Sdtrig disabled (37345–53). |
| 110490 | Preserve `orig_idx` on recursion in `overlaps_same_type` per `model/postlude/validate_config.sail:755`. This also concerns trigger layout. |

The driver runs `rocq c -R . Riscv` on `riscv_extras.v`, `rv64d_types.v`, `rv64d.v` and [Config.v](../proof/k03/Config.v) in order. The historical direct build took 91.73 s, peak reported RSS 2,739,814,400 bytes. `k03_config_valid` checks that the translated validator returns true after exactly three reads of the two-region PMA list. The driver compares that literal with the generated initializer. This assumes the responses and proves nothing about reset. Its assumption report is closed. The report for `try_step` retains 73 external assumptions, including 67 floating-point primitives, four reservation primitives, random input and terminal output.

### What the repairs affect on this path

The 106 arithmetic replacements span 105 lines. In `prelude/prelude.sail:43–47,232–233`, `%` selects the nonnegative remainder with a positive divisor. At `sys/split_access_utils.sail:15–19,77–85` the dividend is the unsigned address. `aligned_fetch_path` checks both addresses equal `0x80000000`, both `Z.rem` results equal mathematical modulo four and both are zero. Compare `postlude/fetch.sail:87–98` with 108687–705 and `sys/pma.sail:278–285` with 40170–74. The PMA check returns `CannotSplit, 0`. The repeated remainder at 39860 cannot change that decision. The split result is one four-byte part, first and last index zero. No division at 39840 is needed. `translated`, `checked_mem` and `fetched` connect these checks to the single bus read.

`TriggerFetchInstr` requires a byte count n and an instruction of 8n bits (`extensions/Sdtrig/sdtrig_types.sail:123`, `core/types.sail:161`, `rv64d_types.v:14479`). In `active_with_trigger` the proof tactic takes the operand from the generated `F_Base` continuation after its PC and privilege reads (109057–67). It rewrites the call with `trigger_disabled`, which gives `Ret None` for **every** payload, privilege and virtual-address flag. `fetch_trigger_exact` checks the saved constructor, PC, linked word and both copies of the width. The fields are `(4, 2147483648, 44040851, 4)` for x5 and `(4, 2147483648, 44040979, 4)` for x6. Replacing just `w` in the four-byte trigger tuple with `to_bits 32 0` preserves the active result and trace but fails the field check. Inspect the tactic and its match against the pinned call site. The theorem checks the captured value. Selecting the site and relating that term to Sail still require review.

The index bounds, search widths and overlap recursion concern inactive trigger paths (`postlude/validate_config.sail:1164–73`, 111230–32). The witness uses `trig_reset_val` for unused storage. The step never reads that slot. It does use the two distinct option registers from the backend patch. It clears the event index and checks the trigger index is empty (29806–7, 37739–43). The trace and frame check both effects. These checks leave other paths and general translation correctness open.

### Small failure cases

With the verified canonical cache installed, start a fresh shell and set up a disposable directory for these separate Sail diagnostics. The Sail inputs below, generated files and Z3 memos all belong there.

```sh
cache="$HOME/dev/kuzelan/kernel-k03-tools-v1/cache"
r="$cache/rocq"
out="$cache/model/full"
export PATH="$r/bin:$r/opam/k03/bin:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export SAIL_DIR="$r/opam/k03/share/sail"
unset SAIL_PLUGIN_DIR
work=$(mktemp -d)
cd "$work" || exit 1
export TMPDIR="$work"
```

Save the following as `zero.sail` and `pair.sail`, respectively.

```sail
type trigger_index = range(0, 0 - 1)
function collect_info(idx : trigger_index) -> int = idx
```

```sail
$include <generic_equality.sail>
$include <option.sail>
enum tdata = {TDATA1, TDATA2, TDATA3}
register written_trigger_index : option((range(0, 0), tdata)) = None()
```

Define this command in that shell and call it once per variant with a fresh input basename. Run expected failures separately and check for exit status 1.

```sh
run_sail() {
  "$r/opam/k03/bin/sail" --strict-var --strict-bitvector --strict-exponentials \
    --require-version 0.20.3 --memo-z3-path "$PWD/$1.memo" \
    --drocq-undef-axioms --rocq --rocq-output-dir "$PWD" -o "$1" "$1.sail"
}
```

With the stock plugin, `run_sail zero` fails with `Function clause has impossible constraints`. Save a copy as `zero_fixed.sail` and replace only `0 - 1` with `1 - 1`. Then `run_sail zero_fixed` succeeds. Still using the stock plugin, `run_sail pair` fails with `Unsupported register type (range(0, 0), tdata)`.

Copy `pair.sail` to `pair_fixed.sail`, then set `export SAIL_PLUGIN_DIR="$out/plugins"`. With the patched plugin, `run_sail pair_fixed` succeeds. In a new copy `pair_collision.sail`, append `enum k03_pair_written_trigger_index = {BAD_NAME}` and `register other : k03_pair_written_trigger_index = BAD_NAME` on separate lines. Running `run_sail pair_collision` fails with `Rocq register type name collides with reserved k03_pair_ prefix`. These tests cover only generation. The emitted Rocq files are inspection artifacts.

## ISA and profile choices

Source paths below are relative to [model/](https://github.com/riscv/sail-riscv/tree/23337e32c831e3cb569f5c3ffd7e3bfea1c62524/model).

* **Volume I 20191213, chapters 2, 3, 5 and 9.** Use XLEN 64, the I base with E disabled, IALIGN 32 and little-endian instruction bytes. The only true `extensions.*.supported` settings are U, Svbare, Zicsr, Zifencei and Ziccif. The CSR and FENCE.I clauses are in `extensions/Zicsr/zicsr_insts.sail` and `extensions/Zifencei/zifencei_insts.sail`. There is no independent selector for the 2019 edition or those three instruction-set versions. ADDI has the required field positions, 12-bit sign extension and XLEN sum in `extensions/I/base_insts.sail:143–169`. The decode proof covers the linked word. General decoding, reserved cases, CSR side effects and fence semantics remain open.
* **Volume II 20211203, chapter 3.** `core/isa_version.sail` selects Machine ISA 1.12 for specific differences including `menvcfg`, `mconfigptr` and xRET. Newer facilities still occur in the source. Machine privilege is built in. The disabled M extension denotes multiply/divide. All `mutable_misa` flags are false. Require the actual `misa` word with MXL=2 and only I and U set, and `mstatus` with UXL=2 and all other bits zero. See `core/sys_regs.sail:133–193,341–364,1008–1031` for write masks, status and ID storage. Use hart, vendor, implementation and configuration pointer zero, architecture ID 42. S and H are disabled. `satp`, `medeleg` and `mideleg` have no guest access here. Their backing fields can still exist.
* **Additional [device-tree labels](k02-profile.md#required-machine).** Ziccif selects a single aligned fetch without adding an opcode. Zic64b is off despite the 64-byte block parameter. Ziccamoa and Ziccrse are off with no AMOs or reservations in RAM. Za64rs depends on A or Zalrsc, both off. The profile's observed Ziccrse CPU flag therefore differs. Shcounterenw, Shgatpa, Shtvala, Shvsatpa, Shvstvala, Shvstvecd, Ssccptr, Sscounterenw, Ssstrict, Sstvala, Sstvecd and Ssu64xl have no corresponding enabled S or H facilities here. V is Disabled, with legal unused dimensions VLEN=256 and ELEN=64. Length predicates Zvl32b through Zvl256b still test true by size in `core/extensions.sail:366–375`. These predicates alone enable no vector operation. The target's reported triggers also differ from this model's empty trigger list. Full instruction coverage and target correspondence remain open.

## State representation

| State | Representation and limits |
| --- | --- |
| Trap saves, §§3.1.13–16 | `mscratch` and `mtval` can store full 64-bit words. Nonzero trap-value reporting is configured. With Zca off, use every `mepc` with bits 1–0 zero. `legalize_xepc` and `align_pc` impose this alignment on writes and reads. See `core/sys_regs.sail:874–907` and `exceptions/sys_exceptions.sail:39–49`. |
| `mcause` | Bit 63 marks interrupts. For M writes, `legalize_cause` accepts interrupt codes 1, 3, 5, 7, 9, 11 and synchronous codes 0–9, 11, 12, 13, 15 under these settings. See `core/sys_regs.sail:814–858` and `core/types.sail:170–247,282–367`. This includes S and page-fault codes even though those events need not be reachable. Preserve the entire raw backing word to cover all legal inactive values. Target write legality is unverified. |
| Counters, §§3.1.10–12 | Range independently over 64-bit `mcycle`, `minstret` and CLINT `mtime`. The implemented `mcountinhibit` has writable mask 5, `mcounteren` has writable mask zero. Both start at zero. RV32 high halves are absent. Zicntr and Zihpm are off. Distinguish the backing values from permission to read them. |
| Inactive HPM | Sail models all 29 machine counters and selectors as accessible. The zero writable mask suppresses writes, while reads return stored words (`core/counters.sail:134–245`). Preserve even arbitrary 64-bit inactive counters, including the hardwired-zero case. Use zero selectors for this model. A missing selector on a target needs independent evidence. Array slots 0–2 are unused. `core/events.sail:62` has a no-op Sail dispatch body. |

### Counter shadows and applicability

Volume II §§3.1.10–11 and 3.2.1 describe read-only counter shadows and lower-privilege access controls. Sail also gates the shadow addresses on extension support (`extensions/Zicntr/zicntr_control.sail:18–30`, `extensions/Zihpm/zihpm.sail:74–78`). With the profile’s user counter extensions off, [Witness.v](../proof/k03/Witness.v) checks two different questions.

* `counter_aliases` evaluates the raw `read_CSR` functions in M-mode. The cycle, time, retired-instruction and HPM shadows return their underlying values. `observed` checks this before and after the step.
* `counter_access` checks that `is_CSR_accessible` denies reads of 0xC00–0xC1F even in M-mode. Clearing `mcounteren` alone describes a lower-privilege restriction. It would not explain this result. The machine counter addresses 0xB00 and 0xB02–0xB1F remain readable in M-mode. Time comes from CLINT.

### Why the shadow discrepancy does not affect this ADDI

Volume I lists Counters 2.0 (chapter 10) as draft, separate from the base ISA. Volume II §3.1 gives M-mode access to implemented lower-privilege CSRs. Sections 3.1.10–12 distinguish machine counters, lower-privilege access and inhibition. Section 3.1.11 also allows software emulation of time reads. K0.2 disables user counter extensions and sets `mcounteren=0`. Neither establishes that an implemented shadow can be denied to M-mode. Sail's extra extension gates at 26949 and 27106–20 leave shadow availability and edition agreement open for CSR proofs and qualification.

ADDI executes the integer arm (104116–31, 107193). `try_step` records eligibility from `mcountinhibit.IR` and the M filter before dispatch (33567–69, 39481–87, 109150–58). On success it reads and writes `minstret` directly (109254–65). No clock tick occurs. The five references to `is_CSR_accessible` belong to four `misa` update helpers (27221, 27235, 27315, 27470) and `check_CSR` (38303). None is needed here. The pre/post raw alias observations are separate from execution.

`no_csr_permission_path` in [Coverage.v](../proof/k03/Coverage.v) excludes an unmarked path to that permission function in the generated graph. The [guarded execution](#coverage-before-erasure) separately checks that the instruction stays on the inspected path. Neither check licenses a guest CSR read.

## Fetch and retirement conditions

1. **Sample and dispatch.** Machine software, timer and external interrupts are supported. CLINT occupies `[0x2000000,0x200c000)` with hart 0 MSIP, compare and time offsets 0, `0x4000` and `0xbff8`. The simple interrupt generator is off. `sys/interrupt_implementation.sail` then returns zero for external pending. An idle PLIC is an external premise, with no Sail PLIC model here. `core/interrupt_regs.sail:234–306` samples MSIP and the unsigned timer comparison. Compare zero gives MTIP even for time zero. Only a changed sample calls the CSR callback. `sys/sys_control.sail:117–119,179–187` checks individual enables before delivery. This covers the intended distinction in §§3.1.9 and 3.2.1. The nominal timebase is 1 GHz divided by 100 (`postlude/device_tree.sail:213`). A separate clock tick updates time and can update cycles. No delay bound follows.
2. **Fetch.** The non-C++ body of `get_config_rvfi` returns false (`prelude/prelude.sail:87`). `postlude/fetch.sail` checks alignment, selects width four for Ziccif and calls `fetch_bytes`. `core/addr_checks.sail:18` returns no extension error. Fetch is implicit under `core/vmem_types.sail:136`, so `sys/sys_control.sail:11` keeps M privilege. `sys/vmem.sail:313–314,557,715–760` selects Bare and carries the address through. Sail uses a 64-bit physical carrier on RV64 with 56 implemented bits. No general alias result follows.
3. **Access.** `sys/mem.sail:75–103,254–344` checks memory attributes, splits accesses and checks PMP per part. Require one aligned part in executable coherent ordinary RAM `[0x80000000,0x88000000)`. Physical RAM can be writable independently of the RX ELF segment. PMP has 16 usable entries, G=0, four-byte grain and 54 meaningful address bits on writes (`pmp/pmp_regs.sail:155–164`). All 16 OFF entries must yield the M-mode no-match case in `pmp/pmp_control.sail:90–180`. No enhanced PMP policy is selected.
4. **Bus.** Exclude device overlap at the fetch address. In particular `htif_tohost_base` is mutable model state outside the JSON. `Some(B)` would route the read to the host interface despite the RAM attributes (`sys/platform.sail:48–55,364–381`). [Start.v](../proof/k03/Start.v) expresses this part of ordinary RAM as `ordinary_at_entry`. It allows `None` or any disjoint eight-byte host window. The lemma `host_outside` checks the generated overlap test. For `AK_Read(Read_plain, InstructionFetch())` require a width-four response with no tags from the addressed bytes. `core/phys_mem_interface.sail:215–233` applies `from_bytes_le` on success and exits on abort. Check the response and byte order through the translated memory interface, independently of the expected word.
5. **Execute and retire.** `postlude/step_ext.sail` supplies identity fetch and empty step hooks. `postlude/decode_ext.sail:15` calls `encdec`. In `postlude/step.sail:116–228,269–401`, account for trigger checks, instruction announcement, fetch, decode, `elp`, assignment of `nextPC` and the executed instruction. The captured `fetch_trigger_reentrance` uses `Use_interrupt_enables`, hence MIE clear gives true even with Sdtrig disabled. Track the x0 read and actual integer write (`core/regs.sail:146–229`), then `tick_pc` (`core/pc_access.sail:28`). The M retirement guard reads `minstretcfg.MINH` even with Smcntrpmf off (`sys/platform.sail:228`). Check the increment, event index clear and trigger index assertion. The site comparison below distinguishes same-value writes from skipped writes.

The two memory regions omit the board ROM and other devices. The unused template DTB address `0x1000` lies outside them. Do not run `init_boot_requirements` or infer a bootable C++ emulator configuration. This fixture begins at the instruction boundary with arbitrary x10 and x11. Any extra state restriction requires separate review under the [frozen scope](../evidence/K0.3.md).

## Every maximal path in the translated computation

[Step.v](../proof/k03/Step.v) lines 455–584 give a separate reply relation. Register reads return the stored value and writes update just that register. For exactly `fetch_request` the memory reply uses the addressed bytes in a nested base-256 sum with no tags. This shares the request and generated register primitives with [Effects.v](../proof/k03/Effects.v). It does not consult `answer`, the expected trace or any result. All other effects lack a permitted reply.

`forced_path` requires a reply at each reachable `Next`, a unique value and successor state for every permitted reply, and the same obligation for each continuation on the shorter event list. `Ret` requires the stated result, state and empty remainder. A stuck, exceptional or unsupported node cannot pass. `forced_bound` excludes even a prefix one effect longer than the trace. `forced_unique` considers every `iTrace_match` with permitted events, including `TMChoose` and `TMFailure`, without assuming purity or success. Neither choice nor failure can satisfy the reply obligation, even if absent from a competing event list.

`run_maximal` uses a successful run to prove those properties and exhibit the permitted trace. `maximal_step` supplies that run from `step_execution` under `Start` alone. The guarantee ends at this translated return. It requires the specified RAM and register behaviour and gives no bound on physical time or on upstream translation.

## Which callback sites the instruction reaches

Use B = `0x80000000` and W = `linked_word`, assembled from the four linked bytes. [Step.v](../proof/k03/Step.v) checks the intermediate results in `sites_exact`, the whole run in `step_execution` and the match to the generated effect trace in `observed`. [Effects.v](../proof/k03/Effects.v) supplies the external responses. Its events here are register reads, register writes and one physical memory read. The two printed witness summaries omit this trace.

**Review finding 1.** The direct proof checks the guards and operands at intermediate points. Its retirement guard uses a local match on the returned step. The callbacks themselves return unit (`core/callbacks.sail:14–35`, `sys/callbacks.sail:31–32`, generated lines 24980–25004 and 41221). Passing zero to `xreg_write_callback` while storing 42, or repeating `fetch_callback`, leaves the direct effects and result unchanged. In particular Rocq drops the unused `let '(_) := … : unit in` expressions for memory, fetch and retirement during elaboration. The exported terms cannot recover those occurrences.

The table links the [marker proof](#checking-the-callback-markers) to the direct checks. The mapping from Sail to the generated text and from that text to the marked definitions still requires **static inspection**. From the candidate checkout, compare the guards and arguments as well as order and multiplicity.

```sh
cache="$HOME/dev/kuzelan/kernel-k03-tools-v1/cache"
s="$cache/rocq/sail-riscv-0.17.1/model"
v="$cache/checked/full/rv64d.v"
for f in core/interrupt_regs sys/mem postlude/fetch postlude/step extensions/I/base_insts core/regs core/pc_access
do
  printf '\n%s\n' "$f"
  nl -ba "$s/$f.sail" | grep -E '_callback|update_mip|checked_mem_read|fetch_bytes|F_Base|execute\(|X\(rd\)|wX\(|tick_pc|retired'
done
nl -ba "$v" | sed -n '25030p;25509,25551p;29267,29279p;25579,25582p;29364,29372p;40478,40588p;104116,104131p;107193p;108622,108705p;108944,108975p;109057,109124p;109148,109159p;109192,109197p;109249,109281p'
nl -ba proof/k03/Step.v | sed -n '42,48p;68,72p;112,118p;155,193p;223,241p;266,334p;383,415p;455,510p;579,693p'
```

Follow `try_step` from `postlude/step.sail:269–287` (109148–59). After the empty pre-step hook it samples pending bits, records counting eligibility and enters the active hart. Each site below occurs once on the selected path except the conditional first row.

| Site in order | Sail and generated lines | Link to checked facts |
| --- | --- | --- |
| `csr_write_callback(0x344, 0x80)` | `core/interrupt_regs.sail:234–305`, 29267–79 and 29316–72 | `sample_due` and `sampled` give the store of MTIP for both inputs, even when already set. Only old zero passes `sample_guard`. Then `sample_csr` and `sample_operand` give the two arguments. Only that branch reads `hgeie` and `mip` again to compute the value. |
| `mem_read_callback(Machine, InstructionFetch(), B, 4, W)` | `postlude/fetch.sail:34–98`, 108622–108705 and `sys/mem.sail:254–351`, 40478–40588 | `masked`, `aligned`, `mode`, `translated_pc` and `protection_ok` lead to the single full-width read. `mem_read` passes all four flags false to `mem_read_priv_meta`. Its `Ok` arm uses the value in `read_operand` before dropping metadata. The bus request itself carries no privilege field. |
| `fetch_callback(B, W)` | `postlude/step.sail:116–149,193–203`, 108944–75 and 109057–74 | With no pending trigger, interrupt or address trigger, the identity hook passes `fetch_operand` through. Only the `F_Base` arm runs. After instruction announcement it reads PC for this site, then checks the instruction trigger and calls `ext_decode`. |
| `xreg_write_callback(rd, 42)` | `postlude/step.sail:211–223`, 109093–109124, `extensions/I/base_insts.sail:143–169`, 107193 and 104116–31, `core/regs.sail:146–230`, 25413–25551 | `actual_decode` gives ADDI. With `elp=0`, the code writes `nextPC=B+4` directly. `zero_operand` plus the sign-extended 42 supplies `in_v` through `wX_bits`. The stored conversion is identity (25030). After the write, `write_guard` tests only nonzero rd and `write_operand` recovers the five bits. This includes old x5=42. `actual_execute` returns success directly, without `ExecuteAs`. |
| `pc_write_callback(B+4)` | `postlude/step.sail:314–316,361–364`, 109192–97 and 109249–53, `core/pc_access.sail:28–30`, 25579–82 | `actual_step` gives `Step_Execute(Retire_Success(), …)`. The hart stays active through the disabled count-trigger check. `pc_operand` gives the read of nextPC, write of PC and readback used here. Neither the trap handler nor `set_next_pc` with its redirect callback runs. |
| `instret_callback()` | `postlude/step.sail:366–399`, 109254–79 | Compare the local `retired` match in Step.v with the generated success arm. `retirement_guard` holds. Counting additionally uses `eligible`. After the increment, empty event dispatch, event index clear, trigger assertion, disabled RVFI and empty post-step hook, only `retired` guards this site. The call to `try_step` returns false before any clock tick. |

For either linked destination the order of events in `step_trace` is `sample_trace` (9 events from old zero, 7 from old MTIP), `count_trace` (5), `active_trace` (8 before fetch, 95 for fetch including 78 PMP reads, 8 for execution) and `retirement_trace` (10). Counting these lists gives 135 and 133. The writes in order target `mip`, `minstret_increment`, `nextPC`, the decoded register, PC, `minstret` and `written_event_index`. The last stores `None` even though the old value was already `None`. The physical read falls between the second and third writes. Repeated intermediate lemmas do not add bus accesses to the complete step.

### Checking the callback markers

The [generator](../tools/k03_callbacks.py) copies 12 definitions from the pinned, repaired `rv64d.v` before Rocq elaborates them. Six contain callback sites. The others pass the marker through the call chain. A marker carries a typed `Call` with the arguments at that site. A second text pass reconstructs each definition from the markers, checks any retained callback against its marker and compares the result to the original text. Check both arms of the memory result, both fetch widths and the conditional integer and retirement sites. The last uses the generated `retired` flag. The table above gives the expected calls on the selected path.

* **Silence the markers.** With `silent` returning unit immediately, the twelve `erase_*` equalities recover the original functions. In particular `erase_try_step` checks equality of the computations before choosing any responses. This would still hold if a marker carried the wrong data.
* **Observe them.** [Callbacks.v](../proof/k03/Callbacks.v) lets any function `tag` choose a 64-bit register for each `Call`. Each marker reads that register once and ignores the answer. For every state satisfying `Start` and every such tag, `full_logged` checks the entire run with those reads interleaved at the predicted positions. At each site `record_called` requires equality of the actual and predicted `Call` including all arguments. The return is false and the final state is the same as in `step_execution`.
* **Separate markers from ordinary effects.** For any test `f : Call -> bool`, select x30 for false and x31 for true. Neither is read by the direct step. `exact_sites` checks that the sequence of these register **names** encodes `map f (predicted p)` and removing just those reads recovers the exact direct trace. Their stored values may be equal. For example, a test for an integer callback carrying 42 distinguishes the wrong operand. Even a constant test reveals a duplicate.

| Old mip | Calls in table order | Marked events | Direct events |
| --- | --- | ---: | ---: |
| 0 | All six | 141 | 135 |
| 0x80 | Last five | 138 | 133 |

`event_counts` checks these lengths. The extra reads are proof observations only. The marked runs concern the two linked ADDIs and both pending inputs under [the supplied responses](../proof/k03/Effects.v). The source translation, choice of definitions and text mapping remain trusted. Check `exact_sites` against the full step’s 73 external dependencies. No result for arbitrary handlers, other instructions or all upstream executions follows.

### Coverage before erasure

[The coverage generator](../tools/k03_coverage.py) scans the repaired `rv64d.v` before pure calls disappear. It matches 5,184 declaration positions to `rv64d.glob` (SHA-256 `5753c88e70ad2481f8eb056bef9b4f2028dfe0e254f8172d42d04643ecb95898`). Its 27,263 local name occurrences include all 27,018 distinct resolved local reference positions, plus possible shadowing and recursion. For 29 endpoints it requires exact position agreement. The 27 callback names have 143 records at 119 positions in 52 definitions. There are also two `sail_instr_announce` and five `is_CSR_accessible` references.

A reverse search finds definitions that may reach an endpoint. Alongside the original 12, inspect `find_highest_priority_pending_trigger`, `match_memory_trigger_before`, `match_icount_triggers`, `translateAddr` and `translate_vs_stage`. Bare translation enters the last helper. The disabled instruction-count check skips its trigger callback. The generated `Guard.v` keeps repetitions and classifies each reference.

| Treatment | Occurrences | Check |
| --- | ---: | --- |
| Unmarked | 26,950 | `graph_checked` verifies closure of an identifier range containing `try_step`. `graph_coverage` excludes all 29 endpoints along any unmarked path, including cycles. |
| Observed | 10 | Eight callback positions include both memory outcomes and both fetch widths. Two announcements use a separate marker. |
| Guarded | 303 | Insert an arbitrary `M unit` action before each remaining potentially relevant call. There are 283 in `execute`, 11 in `try_step`, four in the pending-trigger search and one each in the two trigger matches, `fetch` and the two translation functions. |

The generator reverses the edits and compares the text. Seventeen `erase_guarded_*` theorems recover the original computations with silent markers. `guarded_full` checks the exact run for every barrier action, even failure. Thus a reached barrier cannot hide behind a no-op. In [Coverage.v](../proof/k03/Coverage.v), `guarded_exact_sites` combines graph closure, silent erasure and `Maximal` for both the original and guarded computations. One internal 32-bit announcement carries W after the memory marker and before the PC read preceding the fetch marker. For every Boolean test of width and word, x28 and x29 label its result. Dropping that read recovers the 141 or 138 marked events. Dropping the callback reads then recovers the 135 or 133 direct events.

Rocq checks the emitted graph and computations. Trust remains in the Sail translation, identification of hooks, scanner and `.glob` format, text transformations and correspondence of graph edges to calls, barriers, guards and typed operands. A shared mapping error could survive the inverse. Review the generated definitions against both input texts. Binding comparisons cannot certify implicit arguments, notations, coercions or instance selection.

### Replay and controls

Follow the [trial sequence](../evidence/K0.3.md#reproduction). After `Witness`, the [driver](../tools/k03.py) runs `callbacks`, `coverage`, `Lifted` and `Replay` before `Step`. Check the 12 original erasures and all 64 Replay reports (17 guarded erasures, 32 Step reports through `fetch_trigger_exact`, eight callback and seven coverage proofs). Require both `exact_sites` and `guarded_exact_sites`. With `--universal` the same trial also checks the combined section, including both sets of markers. With `--mutate --universal` require successful x6 execution followed by the fixed x5 rejection in each environment. Restore and replay cleanly.

The separate development probe tested two changes to disposable copies of the generated text before marking. To repeat them, give `instrument` a changed string in a fresh disposable build after `Witness`, keeping the original model, proof and predictions fixed. Regenerate and compile `Lifted.v` and `Replay.v` separately for each change. Require silent erasure to pass and `active_logged` to fail for the indicated reason.

* At line 25544 replace only the callback’s `(in_v)` with `(to_bits 64 0)`. Expect 0 in place of 42 despite the unchanged register write.
* At line 109060 repeat the entire fetch callback binding. Expect an extra fetch marker before the privilege read.

Use that spelling of zero. The extra parentheses in the earlier probe’s `((to_bits (64) (0)))` stop the format-specific text check before Rocq runs. A text mismatch alone is inconclusive. Restore the unmodified input and recheck. See the [step record](../evidence/K0.3.md) for separate trial evidence.

For a separate coverage control, guard the active `translate_vs_stage` call in the generated body. Silent erasure should still pass. Require `guarded_active` to fail and check the extra x27 read between translation and memory in a separate diagnostic. Moving only the base announcement past the fetch marker should instead fail at the expected announcement before the PC read. Keep the direct effects fixed, inspect each changed trace and restore. A scanner rejection for a missing helper or unresolved site tests inventory checks only.
