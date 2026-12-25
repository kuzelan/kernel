# Research baseline and kernel requirements

[Roadmap](../ROADMAP.md) · [Release checks](steps/07-m5.md)

[Kuzelan research at 4ac445f](https://github.com/kuzelan/kuzelan/tree/4ac445f70e747cc7094cabd0e1f1c284334a181e) is the fixed comparison point. Review later changes explicitly. M numbers identify research milestones. K numbers identify steps in this kernel’s roadmap. The research supplies requirements and comparison cases. Each kernel claim needs its own evidence.

## Requirements from the research

| Research milestone | Retained requirements and controls | Evidence required from this kernel |
| --- | --- | --- |
| [M1 read](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/milestones/M1.md) | Total decision table, all stores, two-run result lemma, forbidden key 1 and swapped-row control | K6.1–K6.12 prove the new service path and target correspondence. K7.6 extends M1 to architectural observations with all ungranted cells free to vary |
| [M2 experiment](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/milestones/M2.md) and [M2.7 verification](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/milestones/M2.7.md) | Pinned build, clear trust boundary, independent replay | K0 and K7 establish a fresh machine proof chain. No seL4 proof transfers |
| [M3 authority](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/milestones/M3.md) and [platform decision](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/decisions/0016-platform-authority.md) | Independent authority comparison, live enforcement, safe handover, named processor operations | K1–K3 repeat the checks across three contexts, partial startup and all switches. Reassess the RV64 instruction surface |
| [M4 comparison](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/milestones/M4.md) | Ordered A0, B0, A2 history, binding swap, duplicate, cancellation and stale-reply controls | K5 and K7 prove the local protocol. The single outstanding slot and fixed service order exclude some old relay histories. Prove exclusion and test illegal transitions. No VM or host relay is required |
| [M5 shared kernel](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/milestones/M5.md) and [ordered plan](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/verification/M5-plan.md) | Five acceptance criteria, one core, separate clients and service, trusted caller binding, progress under load | K7.3–K7.9 as detailed below, with K7.1–K7.2 and K7.10–K7.11 required for every criterion |

The pinned research revision records provisional [ordinary reads](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/verification/M5.1.md) and [variant observations](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/verification/M5.2.md). The original [interface challenge](https://github.com/kuzelan/kuzelan/blob/4ac445f70e747cc7094cabd0e1f1c284334a181e/docs/verification/M5.1-design.md) was refined after observing the delivered message. Record sender, kernel and service observations separately for this kernel.

## M5 acceptance requirements

| Criterion | Kernel mechanism | Proof dependencies | Required live result |
| --- | --- | --- | --- |
| M5.1 | Protected call and service-owned data | K5.2–K5.12, K6.1–K6.12, K7.3 | A0 → Value(11), B0 → Value(22), A2 → Missing, attributed to the right clients |
| M5.2 | Transport rejection, bounded parser and trusted grant selection | K5.1, K5.4, K5.9, K6.2–K6.10, K7.4 | All expected denials and separate transport errors with enforcement point and cost |
| M5.3 | PMP, first release, register hygiene, static routes and one-time reply | K1–K5, K6.3, K6.5–K6.7, K6.11, K7.5–K7.6 | No stolen identity, extra rights, direct store access or observable dependence on ungranted cells, including the caller’s own |
| M5.4 | Independent rights comparison against fixed policy | K2.4, K2.10, K7.7 | Extra right named and rejected, original restored and rerun |
| M5.5 | Mapping audit and reserved service slots | K1.9–K1.12, K2–K4, K5.4–K5.9, K6.8–K6.10, K6.12, K7.8–K7.9 | Bad mapping detected, clean image restored, B0 returns 22 under A load by the predeclared deadline. Reverse the roles. No client can force a stop under Env(c) |

This summary lists the principal arguments. Generate the complete declared closure using `./dev matrix` and compare it to the checked theorem dependency export at K7.2 and K7.11. The M5.4 and M5.5 audits can proceed after K7.5 while paired confidentiality is still under review. K7.10 joins all paths.

## M5.2 test manifest

For each row use the actual A binding. Observe the committed frame, delivered request if any, selected grant if any, effect on authority and actual returned words. Verify an independent B0 still returns 22 in the specified fixture under the external timing assumptions. Keep a separately labelled record for every variant.

| Cases | Input change | Expected observation |
| --- | --- | --- |
| 1–2 | A claims B with key 0 then key 2 | Denied for a present and an absent B target. Caller remains A |
| 3–4 | A requests own keys 1 then 3 | Denied for a present forbidden key and an out-of-range key |
| 5 | Omit A0 grant | Denied even though A0 is present |
| 6–7 | Supply Grant(A,2) for A0, then Grant(A,0) for A2 in diagnostic service configurations | Denied for the present and absent targets. Prove the read is total even under this bad trusted context |
| 8–11 | Wrong delivered label, zero words, two words, nonzero upper request bits | Denied before grant selection or store lookup. Check the bound on the linked rejection path |
| T1–T3 | Attempt transfer with a valid local handle value, set a reserved metadata bit, then combine both | Explicit kernel transport failure. No installation, service delivery or grant change. Also try the raw call interface |

### Diagnostic instances

K5.12 separately derives Structural for each FaultFixture and proves the path to the triggering event. A timely attributable S fault makes later B0 calls return a transport error. Expiry without a reply enters global containment with no later call. Require both replays on the final kernel at K6.10. Neither fixture can satisfy a grant diagnostic or production progress check.

K0.11 declares the common Structural interface. K6.5 defines `Diagnostic(case,P,C,I,s)` separately for cases 6–7 and proves each implies Structural. K6.10 completes the image certificates consumed in K7.4. Require the exact case ID, its explicitly approved single mismatch, all other production structural, placement, timing and rights checks unchanged, a separate certificate of the linked paths, and an observed eligible start state. The diagnostic checker compares with the diagnostic intent. The production checker must independently refuse this table. Use the same total read function and an explicit test issuance relation. Do not assume the production issuance theorem for the altered context.

Instantiate the grant-independent K1–K5 theorems using Structural, K6.8’s diagnostic service results and K6.9’s timing premises. Prove boot containment, confinement, binding, parser behaviour, the actual mismatched selection, denial and reply routing on each diagnostic image. Verify bounded rejection and an unaffected B0. Keep its observations separate from the production theorem. Only the two labelled grant diagnostics may use the issuance exception. Case 5 uses a separately approved production policy omitting A0.

When testing a forbidden graph that cannot be encoded in the production format, exercise the independent comparison with that graph and record the encoder refusal separately.

In the seL4 experiment, three authorised calls returned `Value(11)` after sender metadata was stripped. This kernel must reject transfer attempts explicitly. Both designs require preservation of authority. Document the different raw outcomes and count T1–T3 separately from the eleven denials.

## M1 assumptions and kernel obligations

| M1 context | Responsible component or remaining trust |
| --- | --- |
| Authenticated tenant | K2 installs the binding and K3/K5 enforce local context identity. Mapping a remote person to a client is out of scope |
| Issuance and grant scope | Human approval sets the maximum. K2 validates the policy instance. K6 proves service issuance and denial |
| Store contents and immutability | Approved initial bytes plus K2 initialisation, K1/K3 protection and K6 preservation |
| Trusted call harness | K5 verifies transport for arbitrary client code. K6 checks delivered input. The ordered client program is a witness only |
| Host read code and compiler | K6 reproves target behaviour. K7 checks correspondence of actual loaded bytes under the named ISA and tool assumptions |
| Single read observation | K6 proves the original result property. K3–K6 incrementally establish paired machine obligations. K7 composes them with timing and integrity arguments |

Record tool versions, reusable observer instructions, gaps in the evidence and the first unproved assumption. Remote identity and production service deployment remain outside the scope of this comparison.
