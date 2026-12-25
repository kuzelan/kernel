# K0.2 · Candidate RV64 machine and handoff

[Requirement](steps/00-foundation.md) · [Entry contract](contract.md#entry-and-rejection) · [Claim and controls](../evidence/K0.2.md)

[Specification baseline](#specification-baseline) · [Target qualification checklist](#target-qualification-checklist)

**Proposed, unqualified.** This profile fixes one abstract handoff. The observations below come from a paused machine without an image. No guest instruction ran. Any required setting that is unknown, unsupported or inconsistent blocks target qualification.

## Specification baseline

Use these two RISC-V PDFs for the ISA rules in this profile, [K0](steps/00-foundation.md#fixture-and-timer-scope) and [K1](steps/01-memory.md). Check the SHA-256 of each PDF. The dates below are the cover dates.

* [Volume II, Document Version 20211203](https://docs.riscv.org/reference/isa/v20211203/_attachments/riscv-privileged.pdf), 4 December 2021. Chapter 3 specifies the ratified Machine ISA 1.12. Use §3.1.6.2 for SXL and UXL, §3.1.9 for interrupt eligibility and re-evaluation after xRET, §3.2.1 for the timer, §3.3.2 for trap return, §3.4 for reset and §§3.7.1–3.7.2 for PMP matching, locks, writes and synchronisation.
  SHA-256 `fd3907c0e0b1e3df91bb5b54e78e575a77c1c144ab320d83e059feacdfa253bc`
* [Volume I, Document Version 20191213](https://docs.riscv.org/reference/isa/v20191213/_attachments/riscv-unprivileged.pdf), 13 December 2019. RV64I 2.1 (chapter 5) extends the base in chapter 2. Use chapter 9 for Zicsr 2.0 and chapter 3 for Zifencei 2.0.
  SHA-256 `f392624cc815cd3f259413cbd9ae2f38678ee930878855a0f4673019410d7554`

Unless marked I, § refers to Volume II. The [contract](contract.md#machine-and-trust-boundary) and this profile select options and impose stricter handoff values. Board addresses, wiring and clock settings are target choices. QEMU parses `priv_spec=v1.12.0` in `target/riscv/cpu.c` (`priv_spec_from_str`). That setting cannot establish conformance. K0.2 checks a state model only. [K0.3](steps/00-foundation.md) must separately pin executable semantics, configuration and translation to the checker, and account for differences from these editions.

## Simulator pin

On 25 December 2026 the proposed simulator changed from QEMU 11.1.3 to upstream **11.2.50**. The runtime flags and handoff requirements stayed fixed. The earlier executable remains a negative control. Check the version and SHA-256 before each run. These identify the observed binaries. They do not authenticate the host or libraries, or guarantee bit-identical rebuilds.

| ARM64 macOS executable | SHA-256 |
| --- | --- |
| Candidate `.cache/k02-qemu-096b0687/build-hmp/qemu-system-riscv64` | `19ca5cf173461c190752a15d1e078117862f5d9335cceb034fab9392ee3c7d40` |
| Control `/opt/homebrew/bin/qemu-system-riscv64` (11.1.3) | `1ae79c9f19c04e1c26333ecafed92e315ebe8eaee9cefa50872b18b0d8447296` |

To rebuild in a fresh `.cache/k02-qemu-096b0687`, place clean, shallow, untagged checkouts of [QEMU](https://github.com/qemu/qemu) at `096b0687e608d8b29fb16768af27c46bb4a44da1` in `src` and [keycodemapdb](https://gitlab.com/qemu-project/keycodemapdb) at `f5772a62ec52591ff6870b7e8ef32482371f22c6` in `src/subprojects/keycodemapdb`. Verify both revisions and the latter against `src/subprojects/keycodemapdb.wrap`. Use macOS 27.0.1, Apple Clang 21.0.0, SDK 27.2, libfdt 1.8.1, GLib 2.90.1, pixman 0.46.4 and zlib 1.2.12.

In that fresh directory prepare a Python 3.13.18 virtual environment `tools` with pip 26.2.2, ninja 1.11.1.4, setuptools 80.9.0 and wheel 0.45.1. QEMU supplies Meson 1.12.0, pycotap 1.3.1 and qemu.qmp 0.0.6. Build locally without installing. Keep the human monitor (HMP) enabled for the diagnostic commands.

```sh
b="$PWD"
mkdir build-hmp
cd build-hmp
export PATH="$b/tools/bin:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export PIP_NO_INDEX=1 GIT_ALLOW_PROTOCOL=file LC_ALL=C
../src/configure --target-list=riscv64-softmmu --without-default-features \
  --enable-tcg --enable-hmp --enable-fdt=system --enable-pixman \
  --disable-download --disable-docs --disable-tests --disable-tools \
  --disable-guest-agent --disable-rust --disable-plugins --disable-werror \
  --disable-install-blobs --disable-debug-info \
  --extra-cflags=-I/opt/homebrew/opt/dtc/include \
  --extra-ldflags=-L/opt/homebrew/opt/dtc/lib \
  --python="$b/tools/bin/python3.13" --ninja="$b/tools/bin/ninja" --prefix="$b/prefix"
"$b/tools/bin/ninja" -j8 qemu-system-riscv64
shasum -a 256 qemu-system-riscv64
```

Record any different digest separately and repeat the observations for that build.

## Reproduce the reset observations

From the kernel checkout root, capture the candidate twice and the control once in separate processes. For the control change only the executable. Use an empty process environment.

```sh
qemu="$PWD/.cache/k02-qemu-096b0687/build-hmp/qemu-system-riscv64"
shasum -a 256 "$qemu"
env -i "$qemu" -version
env -i "$qemu" -machine virt,acpi=off,aclint=off,aia=none,iommu-sys=off \
  -accel tcg,thread=single -icount shift=0,align=off,sleep=off \
  -smp 1 -m 128M -bios none -nodefaults -no-user-config -nic none \
  -display none -serial none -parallel none -monitor none -no-reboot -S \
  -cpu rv64i,priv_spec=v1.12.0,u=on,zicsr=on,zifencei=on,sdtrig=off,pmp=on,mmu=off,svbare=on,num-pmp-regions=16,pmp-granularity=4,pmu-mask=0,debug=off \
  -qmp stdio
```

Keep `-S`. Send one QEMU Monitor Protocol (QMP) object per line, starting with `{"execute":"qmp_capabilities"}`. Use `query-status` before and after inspection (require `prelaunch`, `running=false`) and `query-cpus-fast` (one `rv64i-riscv-cpu`). Finish each invocation with `{"execute":"quit"}`.

* Use `qom-list` on path `/machine/soc0/harts[0]`, then `qom-get` with that path and each property. Inspect every Boolean and `priv_spec`, `num-pmp-regions`, `pmp-granularity`, `pmu-mask`, `num-triggers`, `resetvec`, `marchid`, `mvendorid`, `mimpid` (173 Booleans plus nine named values upstream). The full comparison read all 337 properties. The independent capture used the 182 above.
* Use `{"execute":"human-monitor-command","arguments":{"command-line":"info registers"}}`. Repeat with `info qtree`, `info roms`, `info mtree -f` and the physical reads below. Use the CPU memory view. Never read the interrupt claim register.
* For the flattened device tree (FDT), parse the unique RAM `fdt` address and byte count from `info roms` as hex. Require 40–131072 bytes wholly inside `[0x87e00000,0x88000000)` before reading. Use `xp /Nbx ADDRESS` with that decimal count and hex address. Check address order, count, header magic and total size. Clear seed payloads in memory before decoding with `dtc -I dtb -O dts -` (1.8.1). Omit seed properties and raw bytes from records.
* Resolve each PLIC and CLINT `interrupts-extended` pair by phandle to the unique interrupt controller under the sole enabled hart (ID 0, one interrupt cell). Compare the complete lists and the PLIC `hart-config`. Check the whole `mstatus` word separately. Missing required observations are inconclusive.

```text
xp /5gx 0x1000
xp /1wx 0x2000000
xp /1gx 0x2004000
xp /1gx 0x200bff8
xp /96wx 0xc000000
xp /3wx 0xc001000
xp /3wx 0xc002000
xp /1wx 0xc200000
```

## Paused comparison on 25 December 2026

| Observation | Control 11.1.3 | Candidate 11.2.50 |
| --- | --- | --- |
| Monitor `mstatus` | `0xa00000000` | `0x200000000` |
| PLIC `hart-config` and FDT interrupts | `M`, 11 and 9 | `M`, 11 only |
| FDT at `0x87e00000` | 4642 bytes | 4622 bytes |
| CPU properties, full and independent reads | 331 and 176 | 337 and 182 |
| `zicclsm` | FDT label, no CPU property | Label absent, property false |
| Test/reset node under `/soc` | `test@100000` | `syscon@100000`, same properties |

All shared property values matched. Six new Booleans were false. The only displayed register change was `mstatus`. The control failed both the status and PLIC comparisons. Both upstream captures matched, as did a separate [independent inspection](../evidence/K0.2.md#upstream-comparison).

Upstream `info qtree` displays `ffffffffffffffff` as the MMIO base for PLIC, MTIMER and SWI and adds `memory=""` to the hart array. The reason is unverified. Use the CPU view of `info mtree -f` for observed addresses. Both builds showed the same 25 ranges, including those three devices at `0xc000000`, `0x2004000` and `0x2000000` respectively. The FDT and sampled reads agree with that map.

## Required machine

One little-endian 64-bit hart. Check its ID at Entry. Require RV64I 2.1, Zicsr 2.0, Zifencei 2.0 and privileged architecture 1.12, machine and user modes only. Use four-byte instruction alignment, physical addresses, Bare translation, no `satp`, `medeleg` or `mideleg`, no writable ISA selection and no enhanced PMP. Require 56 physical address bits, no high-bit aliasing and 54 meaningful PMP address bits. Exclude independent writers, debugger intervention, hotplug, resets, nonmaskable interrupts and hardware failures during the run.

The instruction surface includes integer operations, fences, hints, environment calls, breakpoints, CSR operations and machine control including privilege return and wait. Require no other executable extensions. In particular disable multiply/divide, atomics, compressed instructions, floating point, vectors and user counter extensions. Privilege checks, unaligned accesses, reserved encodings, user wait behaviour and actual decoder coverage remain open. Compiler flags cannot constrain arbitrary user bytes.

Observed live CPU feature Booleans set to true were `i u pmp svbare ziccrse zicsr zifencei`. Only `hotpluggable` and `realized` were also true. QEMU reported `priv_spec=v1.12.0`, PMP count 16 and granularity property 4. The FDT advertised `rv64i`, `zicsr`, `zifencei` and the following additional attributes.

```text
zic64b ziccamoa ziccif ziccrse za64rs
shcounterenw shgatpa shtvala shvsatpa shvstvala shvstvecd
ssccptr sscounterenw ssstrict sstvala sstvecd ssu64xl
```

Treat each attribute as a target correspondence obligation. In particular, do not infer supervisor, hypervisor or atomic instructions from the labels. The register display includes floating-point state and 64 PMP address names, and QEMU reports two triggers despite `sdtrig=off,debug=off`. The display omits delegation registers and `satp`. These listings cannot establish CSR access, writable masks, absence of effects, instruction revisions, address width, usable PMP count or four-byte grain.

## Physical map

Use half-open hexadecimal intervals. Reserve **everything outside RAM**, conservatively `[0,0x80000000)` and `[0x88000000,2^56)`, including holes and all aliases. These reservations include the following observed or advertised ranges. A device can decode fewer bytes than its reservation.

| Range | Resource |
| --- | --- |
| `[0x1000,0x10000)` | Machine reset ROM |
| `[0x100000,0x102000)` | Test/reset and RTC pages |
| `[0x2000000,0x2010000)` | CLINT, implemented software and timer blocks end at `0x200c000` |
| `[0x3000000,0x3010000)`, `[0x4000000,0x6000000)` | PCI port window and platform bus |
| `[0xc000000,0xc600000)` | Platform interrupt controller (PLIC) |
| `[0x10000000,0x10009000)`, `[0x10100000,0x10100018)` | UART, eight virtio pages and firmware configuration including DMA |
| `[0x20000000,0x24000000)` | Two flash banks |
| `[0x30000000,0x80000000)`, `[0x400000000,0x800000000)` | PCI configuration, low and high memory windows |

RAM is `[0x80000000,0x88000000)` (128 MiB). Reserve `[0x87e00000,0x88000000)` for the FDT. Only the first four pages enter the abstract comparison. No rights over the remaining RAM follow from this layout.

## Clock and interrupt wiring

The pinned single-thread TCG instruction clock selects nominally 1 ns per counted instruction. Both the FDT and timer device report 10 MHz (100 ns per tick). Use aligned little-endian 64-bit `mtimecmp` at `0x2004000` and `mtime` at `0x200bff8`. Require unsigned comparison, with timer pending following `mtime ≥ mtimecmp` subject to propagation delay. Both registers read zero at reset and MTIP was set. No bound on steps per tick, delivery, acknowledgement, wrap or progress follows. K0.10 and K4.2 own those checks.

Require machine software, timer and external interrupts only (bits 3, 7 and 11, mask `0x888`). Software uses 32-bit MSIP at `0x2000000`. External interrupts use PLIC machine context 0. The FDT lists virtio 1–8, UART 10, RTC 11 and PCI 32–35. Reserve all PLIC source IDs 1–95. Require no other active sources. The upstream FDT lists CLINT interrupts 3 and 7 and only PLIC interrupt 11 on this hart, consistent with `hart-config="M"`. Entry requires all individual interrupts disabled at handoff. Only the machine timer may be enabled later. A pending bit alone does not establish delivery.

## Reset, handoff and state comparisons

**Reset observed.** PC was `0x1000` in M-mode. The two ROM words at `0x1018` and `0x1020` contained `0x80000000` and `0x87e00000`. The upstream monitor displayed raw `mstatus=0x200000000`, `mip=0x80` and zeros for `mhpmevent3..31`. The displayed identity words matched the table below. MSIP read zero. Guest CSR values, loaded kernel bytes and eventual control transfer remain unverified.

**Guest status proposed.** For M+U without supervisor mode require exactly `mstatus=0x200000000` (UXL=2, SXL=0) at handoff. The upstream monitor matches this pattern at reset. Reset PC `0x1000` is outside the envelope. Guest readback, legality and the eventual handoff remain unverified and block qualification. No guest read was attempted.

**External requirements.** A future host-approved `-kernel` ELF must place the certified bytes and zero fills. Require direct M-mode transfer through the board ROM, no resident firmware, no aliases or DMA effects and independent confirmation at the first kernel instruction. Require the static settings and wiring above, including PMU mask zero. These settings describe the intended platform and cannot fix detectable handoff values by assumption. Undetectable deviations require external exclusion and block qualification. K2.5 owns faithful placement and K2.10 the comparison.

**BootEnvelope.** Require one hart at PC `0x80000000` in M-mode, capable of the trusted checks, `mstatus & 0x8 = 0` (global MIE clear), effective fetch of the entire independent trusted prefix with its exact bytes, and private scratch readable and writable. Require effective scratch access independently of MPRV. The remaining initial values may vary subject to that minimum, including MPRV, ID registers, performance event selectors, PMP locks, pending bits and individual enables. Loss of trusted fetch or scratch is an external exclusion. No local rejection is assumed there.

**Entry** adds all the following requirements on this profile. Compare whole words unless a mask is given.

| Field | Required at handoff |
| --- | --- |
| Status and ISA | `mstatus=0x200000000`, `misa=0x8000000000100100` |
| Identity | `mhartid=mvendorid=mimpid=mconfigptr=0`, `marchid=42` |
| Performance event selectors | Each `mhpmevent3..31` is unimplemented or has raw value zero. Confirm absence independently for each unimplemented selector. Missing evidence is insufficient, even if the monitor shows zero |
| Interrupts and controls | `mie=mtvec=mcounteren=menvcfg=mcountinhibit=0`, `mip & 0xffffffffffffff7f = 0` |
| PMP | 16 slots, four-byte grain. Every configuration byte and address zero, including unused slots. Four slots needed for S code, data, Store and Grants |
| Devices | MSIP and `mtimecmp` zero. PLIC idle requires zero machine enables and threshold. All 96 priority words, three pending words, three enable words and the threshold read zero at reset |
| Actual bytes | Four consecutive 4096-byte pages at `0x80000000`, `0x80001000`, `0x80002000`, `0x80003000` must match the independent trusted prefix, zero scratch, zero writable stack and prescribed bounded candidate input respectively |

In both predicates x0 is zero. Allow all 64-bit values of x1–x31, `mtime` and inactive counters, either MTIP value and all legal inactive trap saves (`mscratch`, `mepc`, `mcause`, `mtval`). The image input can be any page. Its exact equality to memory says nothing about format or approval.

A readable locked OFF slot 15 (`0x80`) with fetch and scratch intact is inside the envelope and fails Entry. With the same access, changing only `mie` to `0x80`, changing only `marchid` to 43 or removing only stack write access has the same result. Two synthetic changes to `mstatus` also fail Entry inside the envelope. Set it to `0x200021800` (MPRV set, MPP=M, MIE clear) or `0xa00000000` (the 11.1.3 monitor pattern, retained for `monitor_status_rejected`). Actual detection requires safe reads and a proved check. Evidence is insufficient if any classification is missing or incorrect or any readback is missing. Boot success and failure containment remain separate obligations.

## Target qualification checklist

**All rows open. Guest evidence is absent throughout.** The [paused observations](../evidence/K0.2.md#upstream-comparison) cover reset only. Source paths use the [upstream pin](#simulator-pin), with CPU files under `target/riscv/` and board files under `hw/riscv/`.

The target implementer records each check for every indexed member. Step IDs assign future work. The maintainer reviews each assumption for the run. **Minimum** and **Entry** refer to `envelope_exact` and `entry_exact` in the [checked model](../evidence/K0.2.md#checked-model-and-inputs). **External** settings are assumed even with full coverage.

### Platform and instruction set

| Rule or choice | Implementation and paused evidence | Model boundary | Open check and owner |
| --- | --- | --- | --- |
| [Launch settings](#reproduce-the-reset-observations), one hart | 11.2.50 HMP build, one paused `rv64i` CPU | External target, Minimum hart count, `profile_shape` fixes one | Target implementer verifies build inputs, executable digest, libraries, every flag and realised CPU and device configuration per run |
| [Required machine](#required-machine), I chapters 2, 3, 5, 9 and §§1.2, 3.1.1, 3.1.6.4, 3.3 | `tcg/translate.c` dispatches in `decode_opc`. CPU features and FDT labels differ. `big-endian` and `x-misa-w` false, displayed `misa` matches | External instruction set, Minimum assumes check capability, Entry compares `misa` | K0.3 pins RV64 M+U semantics, endianness and alignment. Reconcile every attribute with actual decoding, disabled extensions and immutable ISA selection. K0.12 and K3.6–7 classify all encodings, and check reserved and illegal cases, split and misaligned accesses, fences, waits and privileged operations |
| Bare and no delegation (§3.1.8) | MMU off, `svbare` on. `tcg/cpu_helper.c` returns the input address without MMU translation. Monitor omits `satp`, `medeleg`, `mideleg` | External Bare and no delegation | Target implementer checks forbidden CSR accesses, physical addressing and undelegated traps against K0.3 semantics |
| [Physical map](#physical-map), §§3.6–3.7 | `virt.c` defines `virt_memmap`. CPU view has 25 ranges. Three `qtree` bases remain unexplained | External map. `profile_shape` proves only abstract bounds and disjointness here | Target implementer reconciles both views and FDT. K1.1–3 check 56-bit decoding, high-bit alias rejection, all devices, holes, reserved RAM and aliases |
| [No outside interference](contract.md#progress-assumptions-and-guarantees), §§1.3, 3.4–3.5 | `virt.c` calls `fw_cfg_init_mem_dma`. `debug` and `sdtrig` off, two triggers reported, `hotpluggable` true | External run assumptions beyond a snapshot | Target implementer audits all writer and control paths. Exclude DMA effects, other writers, debugger or trigger intervention, hotplug, reset, NMI and hardware failures throughout the run. Record how each is excluded |

### Handoff and protection

| Rule or choice | Implementation and paused evidence | Model boundary | Open check and owner |
| --- | --- | --- | --- |
| §3.4 resets into M at an implementation-defined vector. [Handoff](#reset-handoff-and-state-comparisons) requires M at `0x80000000` | `boot.c` builds the ROM vector. M at `0x1000`, expected ROM pointers, no ELF | External reset, Minimum mode and PC | K2.5 and K2.10 trace direct ROM transfer without resident firmware. Observe the first kernel PC and privilege before execution |
| [Approved placement](contract.md#entry-and-rejection) and four pages | `virt.c` calls `riscv_load_kernel` for a kernel image. No kernel bytes observed | Independent trusted prefix assumed. Minimum compares prefix, Entry compares both zero fills and input | K0.4 and K2.5 bind segments and zero-fill to approved bytes and state faithful placement as a trust assumption. K2.10 independently compares every offset at handoff. K2.7 checks input structure separately |
| Effective access (§§3.1.6.3, 3.6–3.7) | `tcg/cpu_helper.c` calls `pmp_hart_has_privs`. No prefix, scratch or stack access tested | Minimum assumes prefix fetch and private scratch read/write. Entry also assumes stack write | Target implementer establishes effective access under actual privilege, PMP and MPRV. Exclude lost fetch or scratch externally. K2.6 must prove checks under this minimum, including lock and stack mismatches |
| Status (§§3.1.6, 3.4). SXL must be zero without S. UXL=2 and the complete Entry word are profile choices | `cpu.c` sets XL fields by supported mode in `riscv_cpu_reset_hold`. Monitor `0x200000000` | Minimum checks only MIE=0 in `mstatus`. Entry checks the full word | K2.6 must verify guest reads, legal values and writable masks. Retain both [status mismatches](../evidence/K0.2.md#theorems-and-observations) |
| Identity, `mtvec`, `menvcfg` (§§3.1.2–5, 3.1.7, 3.1.17–18) | `tcg/csr.c` lists handlers. Displayed IDs and both zeros agree | Entry compares all seven words | K2.6 must safely read each field and prove rejection of detectable mismatches, including `marchid=43` |
| Counters and all 29 selectors (§§3.1.10–12) | PMU mask zero. `tcg/csr.c` lists `read_mhpmevent`. Monitor shows zeros | External PMU mask. Entry checks each selector, zero `mcounteren` and readable zero `mcountinhibit` even though §3.1.12 permits its absence | K2.6 checks both reads. For each selector, read zero or establish absence independently and resolve ISA compatibility. §3.1.10 permits hardwired zeros. Neither zero nor the PMU mask establishes absence. K3.7 checks denied user access |
| Allowed variation (I §2.1, §§3.1.10, 3.1.13–16) | One monitor snapshot cannot cover arbitrary register values | `readX` fixes x0. Other integers, inactive counters and trap saves are raw words. This includes illegal saves such as odd `mepc` | K0.3 checks legal representations. K2.6 and K3.1 cover every permitted initial value without assuming reset zeros |
| PMP (§§3.7.1–3.7.2). RV64 encodes bits 55–2 | `cpu_bits.h:452` and `tcg/pmp.c` (lines 617 and 703) mask reads and writes to 54 bits. Properties 16 and 4, 64 address names, displayed zeros, `smepmp` false | Entry checks count, grain and all 16 configuration bytes and addresses. `profile_shape` checks capacity ≥ 4. No enforcement or address-width proof | K2.6 checks initial zeros. K0.9 requires an actual denied U load. K1.4–9 check usable slots, grain, meaningful bits, locks, priority, write/readback, synchronisation and every committed part of split accesses. Verify enhanced PMP stays disabled |

### Interrupts and time

| Rule or choice | Implementation and paused evidence | Model boundary | Open check and owner |
| --- | --- | --- | --- |
| [Wiring](#clock-and-interrupt-wiring), §3.1.9. A single hart may have read-only zero MSIP/MSIE. This profile requires a software source | `fdt-common.c` gates the PLIC supervisor tuple on S support. CLINT 3 and 7, PLIC M only 11, MSIP and sampled PLIC words zero | External wiring. Entry checks MSIP, three enable words and threshold. Priority and pending samples are reset observations | Target implementer verifies every source ID, machine context, MMIO width and route. Exclude extra sources. K2.6 checks idle values without reading claim |
| Eligibility (§§3.1.9, 3.3.2) and timer (§3.2.1) | `hw/intc/riscv_aclint.c` uses unsigned `mtimecmp ≤ mtime`. Both zero, `mip=0x80`, `mie=0` | Entry checks zero compare, individual enables off and only MTIP allowed pending. `mtime` is free | K2.6 checks handoff. Target implementer checks aligned 64-bit accesses. K0.10 must prove timer delivery and one logical expiry at every arrival boundary despite delayed MTIP changes. Recheck eligibility immediately after xRET and relevant CSR writes |
| Constant-frequency timer (§3.2.1), local 10 MHz and instruction clock | FDT and device agree. `accel/tcg/icount-common.c` shifts counts and can advance virtual time while idle with sleep off | External clock. No step or delay bound | K4.2 must qualify the clock on unpaused runs and check waits, polling, wrap and uniform instruction, memory, timer and interrupt bounds. K4.3 must prove acknowledgement and rearm |

### Evidence and decision

* K2.10 must tie each read-only observation to the correct run, state and [key](../proof/k02/Profile.lean). The monitor uses `riscv_csrrw_debug` in `cpu.c`. Verify guest-visible values independently. `controls_exact` and `coverage_exact` check classification and presence. The model assumes truthful observations.
* Follow [the controls](../evidence/K0.2.md#witness-and-counterexamples). The complete synthetic witness matches. Withhold `mie` and `diagnostic_exact` gives **insufficient** even with Entry true. Incomplete coverage takes priority even when reset PC fails the minimum. The paused capture cannot yield a complete handoff verdict. With full coverage, lost fetch gives **outside**, while a readable locked OFF slot with the minimum intact gives **mismatch**.
* Keep 11.1.3 as the failed status and wiring control. Require isolated [status and PLIC changes](../evidence/K0.2.md#upstream-comparison) to fail independently and clean restores to pass both comparisons. Omissions and incomplete captures stay inconclusive. Reject unsupported, conflicting or unknown required settings for qualification.
* Keep a separate record per executable and image. A changed edition, profile, implementation, launch, toolchain, layout, binary, observer or assumption [invalidates affected evidence and dependants](proofs.md#record-format) until replay or checked transfer. No result here qualifies QEMU or carries over to physical hardware.
