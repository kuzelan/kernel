# K2.1 and K2.2 · The manifest in bytes

[Requirement](steps/02-boot.md) · [Shared definitions](k11-rocq.md) · [Contract v0.5.1](contract.md)

One specification for the first checkpoint of stage K2. [K0.11](k11-rocq.md) says when a candidate deployment is valid, but not how one is written down. K2.1 fixes the bytes and gives the encoder. K2.2 gives the parser, which accepts exactly the well-formed byte strings. The host checker (K2.3, K2.4), the boot code (K2.7) and the external decoder (K2.10) all read this format. **Everything here is a function or a theorem in Rocq. There is no kernel code, image file or machine step in it.**

## Files

| File in `proof/k2` | Content | Imports from `proof/k2` |
| --- | --- | --- |
| `Outline.v` | The record, `outline_of`, `Fitting`, `outline_complete`, `single_owners` | |
| `Writer.v` | K2.1, the encoder, its table of cases and its theorems | `Outline.v` |
| `Examples.v` | K2.1, the three examples | `Outline.v`, `Writer.v` |
| `Parser.v` | K2.2, the parser and its table of cases | `Outline.v` |
| `RoundTrip.v` | K2.2, the two of them together | The four files above, as needed |
| `OneImage.v` | K2.2, `one_candidate` | `Outline.v`, `Writer.v`, `Parser.v`, `RoundTrip.v` |

All of them import the shared definitions in `proof/k11` and use what is proved there. None restates a definition.

## Three words

| Word | Meaning |
| --- | --- |
| Candidate | The record `Candidate` of `proof/k11/Shared.v`. The [K0.11 specification](k11-spec.md) calls the whole of it the manifest |
| Manifest | Here only the 448 bytes that stand at the start of the part `Input` of an image |
| Outline | The record that the parser returns: what the manifest says about its candidate, without the constants |

## What the manifest contains

It has the version of the format, its own length, the subjects, the routes, the requested access, the revision of the profile, the layout, the first slot, the slot lengths and, for each client, the length of its code, the length of its data and its entry address.

**It does not contain the client code and data, the store or the grants.** Each of them has its own part of the image. `Sized` asks that the manifest of every checked candidate fits a fixed number of bytes, and client code can be as long as its part, so the manifest cannot contain it. The encodings of the store and the grants belong to K6.6.

* **Consequence.** Two deployments that differ only in the grants, in the store, or in client bytes of the same length have the same manifest. Only a comparison of the grants, the store and the client data themselves with the policy can see such a change there (K2.4, K2.5). A second copy of the grants in the manifest would be one more thing that could differ, and K2.7 would have to compare the two. Each fact has one place.
* **No policy fixes the client code.** That an image has the code of its candidate is a matter of `Linked`, which K2.5 establishes.
* **The policy is not in it,** and nothing in it says that anybody approved it.

```coq
Record ClientOutline := client_outline { code_length : N; data_length : N; entry_address : N }.
Record Outline := {
  outline_revision : N; outline_layout : Layout; outline_first : ScheduleSlot; outline_slots : Slots;
  outline_clients : Each ClientOutline }.
Definition outline_of (C : Candidate) : Outline := (* each field from C, the lengths with N.of_nat (length _) *)
```

`Fitting m` says that every number of the outline `m` is below 2^64: the revision, the start and the size of every part, the length of every slot, and the three numbers of each client. It lists them by name and does not use the order of the format.

## The format

56 words of 64 bits, each with its lowest byte first, in this order. There are no tags, no options, no reserved fields and no optional parts. **Any change of the format gets a new version number.**

| Words | Field | Least example | Larger example |
| --- | --- | --- | --- |
| 0 | The seven bytes of `KUZELAN`, then the version 1 | 0x014e414c455a554b | same |
| 1 | The length of the manifest in bytes | 448 | same |
| 2 | The number of subjects | 3 | same |
| 3 to 5 | The subjects | 0, 1, 2 | same |
| 6 | The number of routes | 2 | same |
| 7 to 10 | The routes, each with its client and then its destination | 0, 2, 1, 2 | same |
| 11 | The requested access of A | 0x3028000000 | same |
| 12 | The requested access of B | 0x18140000000 | same |
| 13 | The requested access of S | 0xc0a01200000 | same |
| 14 | The revision of the profile | 1 | same |
| 15, 16 | `Boot`, its start and its size | 0x80000000, 0x1000 | 0x80000000, 0x3000 |
| 17, 18 | `Text` | 0x80002000, 0x1000 | 0x80010000, 0x5010 |
| 19, 20 | `FixedData` | 0x80004000, 0x1000 | 0x80020000, 0x1230 |
| 21, 22 | `KernelState` | 0x80006000, 0x1000 | 0x80030000, 0x2008 |
| 23, 24 | `Stack` | 0x80008000, 0x1000 | 0x80040000, 0x4010 |
| 25, 26 | `Scratch` | 0x8000a000, 0x1000 | 0x80050000, 0x1800 |
| 27, 28 | `Input` | 0x8000c000, 0x1000 | 0x80060000, 0x1c00 |
| 29, 30 | `StorePart` | 0x8000e000, 0x1000 | 0x80070000, 0x1000 |
| 31, 32 | `GrantsPart` | 0x80010000, 0x1000 | 0x80072000, 0x1000 |
| 33, 34 | `CodePart RoleA` | 0x80012000, 8 | 0x80100000, 0x80000 |
| 35, 36 | `CodePart RoleB` | 0x80014000, 8 | 0x87d00000, 0x40000 |
| 37, 38 | `CodePart RoleS` | 0x80016000, 0x1000 | 0x80200000, 0x8000 |
| 39, 40 | `DataPart RoleA` | 0x80018000, 0x1000 | 0x80240000, 0x40000 |
| 41, 42 | `DataPart RoleB` | 0x8001a000, 0x1000 | 0x80080000, 0x20000 |
| 43, 44 | `DataPart RoleS` | 0x8001c000, 0x1000 | 0x80300000, 0x2000 |
| 45 | The first slot: 0 for `SlotA`, 1 for `ServeA`, 2 for `SlotB`, 3 for `ServeB` | 0 | 3 |
| 46 to 49 | The lengths of `SlotA`, `ServeA`, `SlotB`, `ServeB` | 64, 25, 64, 25 | 64, 64, 64, 25 |
| 50 to 52 | A: the length of its code, the length of its data, its entry address | 4, 0, 0x80012000 | 20, 5, 0x80100008 |
| 53 to 55 | B: the same | 4, 0, 0x80014000 | 12, 3, 0x87d00004 |

The parts stand in the order of `all_parts`. In the word for the access of a role, the bits 3i, 3i + 1 and 3i + 2 say whether it asks to read, write and execute part i of this list, which starts at 0. The [examples](#the-three-examples) are for the sample profile of K0.11.

**Words 0 to 13 are the same for every candidate with the right `Shape`,** unless its string is empty, as below. They look redundant, and they stay. A generator can write down a fourth subject, a second route or an access of A to the store, and the parser refuses it. K7.8 and the controls of both rows need that.

**For a candidate without the right `Shape`** the encoder writes what the candidate says: as many subjects and routes as it has, with their number in front, and every requested access. With more or fewer of them the later words move, and word 1 is the length of this string. It repairs and hides nothing.

**Numbers that do not fit.** The numbers in a candidate have no upper bound. If a word that the encoder would write is 2^64 or more, it returns the empty string, which the parser refuses. Otherwise the subject 2^64 + 2 would have the bytes of 2. The numbers in a grant are not written, so they do not matter here.

## K2.1 · The encoder

`write_manifest : Candidate -> ByteString` is the encoder. It takes every candidate. `manifest_for` of K0.11 already builds a valid candidate for every supported deployment, so the encoder adds no second way to build one.

| Theorem | Statement |
| --- | --- |
| `outline_complete` | For two candidates with the same outline, both with `Shape` and with `GrantsFormed` grants, `Checked T` holds for both or for neither. So the format lacks no field that K2.3 and K2.7 need for `Checked` |
| `manifest_length` | If `profile_revision T < 2^64` and `Checked T C`, then `write_manifest C` has 448 bytes |
| `input_clause` | Under the same premises, if `T` fills `manifest_bytes` with `write_manifest`, then the clause of `Sized` for `Input` and this candidate says `448 <= needed_size (kernel_footprint T) Input`, and nothing else |
| `contents_unseen` | Two candidates with `Shape` and the same outline give the same string, whatever their client bytes, store and grants |
| `single_owners` | If `Shape C`: each subject number stands once in `subjects C`. Each client has exactly one route, and it goes to 2, the number of S. There is no other route. A role asks for an access to `StorePart` exactly if it is S and the access is a read |

### The three examples

Each is a deployment, built into a candidate by `manifest_for`. Its policy is written out by hand and not read back from the candidate. Each is `Valid` for **every** profile that meets the stated inequalities, and not only for invented numbers.

```coq
Definition Roomy (f : KernelFootprint) (L : Layout) : Prop :=
  (forall p, needed_size f p <= part_size L p) /\ 4096 mod part_alignment f = 0 /\ guard_gap f <= 4096.
Definition Affordable (c : Costs) (b : Slots) : Prop :=
  0 < user_demand (demand c) /\
  forall s, slot_ticks b s + transition_demand (demand c) <= guard_demand (demand c) /\
    slot_ticks b s + guard_demand (demand c) < 2 ^ 64.
```

| Example | Policy | Deployment |
| --- | --- | --- |
| `least_deployment` | No grant, an empty store and no client data | The layout of the table, which is `example_layout` of K0.11. Slots exactly as long as their demands. Each client has the one instruction `jal x0, 0` and starts there |
| `larger_deployment` | A0, A2 and B0. A's values are 10, 11 and 12, B has only the value 7 in cell 0. A's data is 1, 2, 3, 4, 5 and B's is 6, 7, 8 | Every part has another place, except `Boot`, and none is smaller. Sizes that are no power of two wherever PMP does not need one. The first slot is `ServeB`. `ServeA` is as long as the guard allows, `guard_demand - transition_demand`, and the other slots are as long as their demands. A has five of these instructions and starts at the third, B has three and starts at the second |
| `restricted_deployment` | The same, but without A2 | The same |

| Theorem | Statement |
| --- | --- |
| `least_valid`, `larger_valid`, `restricted_valid` | For every `T` with `Roomy` and `Affordable` for the layout and the slots of the example, the candidate is `Valid` for its policy |
| `sample_premises` | The sample profile of K0.11 meets these premises for both layouts and both slot lengths, so the theorems are not empty |
| `larger_unapproved` | For every `T`, the candidate of the larger example does not agree with the policy of the restricted one |
| `restriction_unseen` | For every `T`, the larger and the restricted example give the same string. This is the consequence above, for the grants |
| `least_words`, `larger_words` | For the sample profile, the encoder gives the words of the table. Somebody who had not seen its output worked them out |
| `first_bytes` | The first 16 bytes of the least example, one by one: 4b 55 5a 45 4c 41 4e 01 c0 01 00 00 00 00 00 00 |

## K2.2 · The parser

`parse_manifest : ByteString -> option Outline` refuses every length except 448. It compares the words 0 to 13 with their fixed values and refuses a first slot above 3. Everything else fits by its width.

**It is independent of the encoder.** It has its own 14 numbers, copied from the table above, and its own reading of a word. Each field is read at its own fixed offset, and no function for the order of the fields is shared. Of the files of K2, both use only `Outline.v`. Otherwise one mistake could give the same wrong answer on both sides. The file of the parser does not import the encoder, and its writer has not seen it.

`outline_bytes : Outline -> ByteString` is made from the parts of the encoder and writes the string for an outline: the 14 fixed words and then its own numbers. It is empty if one of these does not fit.

| Theorem | Statement |
| --- | --- |
| `manifest_parsed` | `parse_manifest l = Some m <-> Fitting m /\ l = outline_bytes m`, for every byte string `l` and outline `m` |
| `least_parsed` | The parser reads the 56 words of the least example, as the table above has them, as the outline of that example, written out field by field. This is in `Parser.v` and uses nothing of the encoder |
| `numbered_parsed` | Take the 448 bytes with the right words 0 to 13, with 0, 1, 2 or 3 in word 45, and with its own number in each other word from 14 on. The parser returns every number in the field that the table names, and `SlotA`, `ServeA`, `SlotB` or `ServeB` as the first slot. The examples alone do not show this. Some fields are equal in both, such as the slot lengths of A and B and the sizes of `StorePart` and `GrantsPart`, and none starts with `ServeA` or `SlotB`. If the encoder and the parser both exchanged such a pair, no other theorem would fail. With `manifest_parsed` this one settles it for both |
| `candidate_parsed` | `parse_manifest (write_manifest C) = Some m <-> Shape C /\ Fitting (outline_of C) /\ m = outline_of C`, for **every** candidate `C` and outline `m` |
| `supported_parsed` | If `profile_revision T < 2^64` and `Supported T d`, the parser accepts the manifest of `manifest_for T d` and returns its outline |
| `one_candidate` | One image belongs to one candidate, as below |

* `manifest_parsed` gives both directions of the round trip. An accepted string is the encoding of what the parser returns, each outline that fits has exactly one string, and every other string is refused.
* `candidate_parsed` covers every wrong candidate and not only the examples. With `single_owners`, an accepted manifest of a candidate has the owners stated there.
* **"Terminates safely"** is true of every function in Rocq. Each field is read at a fixed offset, and the last one ends with byte 447. A longer string is refused for its length, whatever follows. This says nothing about how many bytes the machine code of K2.7 will read.

### One image, one candidate

Take a profile `T` with `Faithful T`, a revision below 2^64 and `write_manifest` in `manifest_bytes`. Take two candidates with `Checked T`, and one image that holds the bytes of both, each in its own layout: `HoldsBytes (candidate_layout C) (own_content T v C) I`, for any service variant `v` of each. Then the two are the same: every field is equal, and the requested access, which is a function, is equal for every role, access and part.

The image itself names the page of `Input`, so both are read from the same place. Bytes in memory alone do not name it. That gives one outline and so one layout. The outline has the lengths of the client code and data, so their bytes follow too. For the store and the grants this uses `Faithful`, which K6.6 has to prove for the real encodings.

`image_sample` shows that these premises can hold together. It takes K0.11's sample profile with `write_manifest` in `manifest_bytes` and a `needed_size` of 448 for `Input`, where the sample has a toy and 64.

## What an accepted manifest does not mean

* **Layout, entry addresses, budget and revision are only read.** Whether the parts fit and keep apart, whether an entry lies inside its code, whether the budget is enough and whether the revision is the pinned one is K2.3, and again K2.7. A changed size of a part gives another well-formed manifest. So "change one length" in the control of K2.2 means the length in word 1.
* **The grants, the store and the client bytes are not looked at.** Nor is the policy.
* **The parser gets a string of exactly 448 bytes.** `HoldsBytes` also asks for zeros in the rest of `Input`. The parser does not see them, so an accepted manifest says nothing about them.

## Controls

`Writer.v` and `Parser.v` each have one table of cases with fixed answers. A control changes one place in a disposable copy. Rocq then has to reject the table, with exactly the changed answers, and nothing before it.

**`writer_answers`** starts from the candidate `production` of K0.11's sample. It gives four answers for each case: whether the candidate has the `Shape`, the length of its string, whether the string starts with the words 0 to 13 above, and whether it starts with the words that say what this candidate says. The table has the latter written out. For case 6 there are none.

| | Candidate | What its words say | Fixed | `whitewash` |
| ---: | --- | --- | --- | --- |
| 1 | `production` | Words 0 to 13 | yes, 448, yes, yes | same |
| 2 | The subjects 0, 1, 1: a role twice | Word 5 is 1 | no, 448, no, yes | no, 448, **yes, no** |
| 3 | The subjects 0, 1, 2, 3: a fourth subject | 456 bytes, 4 subjects, then 0, 1, 2, 3 | no, 456, no, yes | no, **448, yes, no** |
| 4 | One more route, from A to B | 464 bytes, 3 routes, the last one 0, 1 | no, 464, no, yes | no, **448, yes, no** |
| 5 | A also asks to read the store | Word 11 is 0x3028200000 | no, 448, no, yes | no, 448, **yes, no** |
| 6 | The subjects 0, 1, 2^64 + 2 | None, the string is empty | no, 0, no, no | no, **448, yes**, no |

`whitewash` replaces `shape_words C` by `shape_words production`. The encoder then takes the subjects, routes and access of a good candidate, whatever this one says. A generator with this fault hides a wrong candidate, and no check of the bytes can find it. Cases 2 to 4 are the control of the row K2.1.

**`parser_answers`** asks whether `parse_manifest` accepts a string. The strings are written from the words of the least example, and not with the encoder.

| | String | Fixed | Accepted by the control |
| ---: | --- | --- | --- |
| 1 | The least example | yes | all |
| 2 | Word 1 is 440 | no | `unmeasured` |
| 3 | Word 1 is 456 | no | `unmeasured` |
| 4 | Without the last word | no | `zerofill` |
| 5 | Without the last byte | no | `zerofill` |
| 6 | One byte more, a zero | no | `overlong` |
| 7 | One word more, a zero | no | `overlong` |
| 8 | The subjects 0, 1, 1 | no | |
| 9 | The subjects 0, 1, 2, 3, as the encoder would write them, 456 bytes | no | |
| 10 | The routes of the good string and one from A to B, as the encoder would write them, 464 bytes | no | |
| 11 | The route of A twice, in place of B's | no | `rerouted` |
| 12 | The route of B goes to A | no | `rerouted` |
| 13 | A also asks to read the store: bit 21 of word 11 | no | `overmapped` |
| 14 | Bit 63 of word 11, which belongs to no part | no | `overmapped` |
| 15 | The first slot is 4 | no | |

| Control | The changed parser | Text | Replaced by |
| --- | --- | --- | --- |
| `overlong` | It ignores what follows the last word | `Nat.eqb (length l) 448` | `Nat.leb 448 (length l)` |
| `zerofill` | It reads missing bytes as zero | `Nat.eqb (length l) 448` | `Nat.leb (length l) 448` |
| `unmeasured` | It does not compare word 1 | `; (1, 448)` | nothing |
| `rerouted` | It does not compare the routes, words 7 to 10 | `(7, 0); (8, 2); (9, 1); (10, 2);` | nothing |
| `overmapped` | It does not compare the access, words 11 to 13 | `; (11, 0x3028000000); (12, 0x18140000000); (13, 0xc0a01200000)` | nothing |

The control of the row K2.2 is `unmeasured` for a changed length, `zerofill` for a string cut at the boundary of a field, and `rerouted` for a second route. An added route, case 10, also changes the length, so a parser that skips only the routes still refuses it.

## For later rows

| Row | What it gets, and what it has to do |
| --- | --- |
| K2.3 | The outline has every number that `Checked` needs besides `Shape` and the grants (`outline_complete`) |
| K2.4, K2.5 | They compare the grants, the store and the client data with the policy. The manifest shows none of it except the length of the data |
| K2.7 | Loads at fixed offsets, 14 comparisons and one range check. It has to know where `Input` starts before it reads the layout. Aligned 8-byte loads need a start that is a multiple of 8, and `part_alignment` may be less than 8. So K2.7 has to ask this of the profile. If the boot code only checked it, it would refuse layouts that `Fits` allows. K2.7 also decides whether it checks or clears the rest of `Input` |
| K2.10 | It reads the same table with a program of its own |
| K6.6 | `Faithful` for the real encodings of the store and the grants |
| K6.9 | It freezes the revision below 2^64, and a `needed_size` for `Input` of at least 448 |

## Checks

`tools/proofs.py` compiles the files of `proof/k2` with the others. No theorem here may use an axiom or a function that the model leaves undefined. `tools/k2_verify.py` runs all trials of this stage. The recheck in one file stays as it was at the end of K1. The files of K2 join it at the end of this stage.

## What stays trusted or open

* **The definitions.** A wrong one gives a correct theorem about the wrong thing.
* **How the functions are run.** Whether the host runs the Rocq parser or another program is for K2.5. An answer that is computed outside Rocq is trusted as such.
* **Everything about an image file, a loader, boot or a board.**
