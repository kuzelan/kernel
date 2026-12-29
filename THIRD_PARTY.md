# Third-party material

The [project licences](README.md#licensing) cover Kuzelan's own work. Two files also contain text from other projects. Both projects use the BSD 2-Clause licence.

| File | Contains | Taken from |
| --- | --- | --- |
| [sail.patch](proof/k03/sail.patch) | A few lines of the function that the patch changes | `src/sail_coq_backend/pretty_print_coq.ml` in [Sail 0.20.3](https://github.com/rems-project/sail/blob/0.20.3/src/sail_coq_backend/pretty_print_coq.ml) |
| [Config.v](proof/k03/Config.v) | The list `k03_regions`, as Sail prints it for our configuration | [Sail RISC-V model 0.17.1](https://github.com/riscv/sail-riscv/tree/0.17.1) |

[k03_compile.py](tools/k03_compile.py) and [k03-sail.md](docs/k03-sail.md) quote short pieces of the same sources.

The checks also use Sail, the RISC-V model, Rocq, Lean, QEMU and an assembler. The repository contains none of them, and none of the generated models or images. They are installed separately and keep their own terms. Check the notices of every included part before distributing a tool, a generated model or an image.

## Notices

Keep these with any copy of the two files.

Sail:

```text
Copyright (c) 2013-2025
  Kathyrn Gray
  Shaked Flur
  Stephen Kell
  Gabriel Kerneis
  Robert Norton-Wright
  Christopher Pulte
  Peter Sewell
  Alasdair Armstrong
  Brian Campbell
  Thomas Bauereiss
  Anthony Fox
  Jon French
  Dominic Mulligan
  Stephen Kell
  Mark Wassell
  Alastair Reid (Arm Ltd)

All rights reserved.
```

Sail RISC-V model:

```text
Copyright (c) 2017-2025
   ahadali5000
   Alasdair Armstrong
   Alexander Richardson
   Aril Computer Corp., for contributions by Scott Johnson
   Ben Marshall
   Bicheng Yang
   Bilal Sakhawat
   Brian Campbell
   Chris Casinghino
   Christopher Pulte
   Codasip, for contributions by Tim Hutt, Martin Berger and Ben Fletcher
   dylux
   eroom1966
   Google LLC, for contributions by its employees
   Hesham Almatary
   Jan Henrik Weinstock
   Jessica Clarke
   Jon French
   Jordan Carlin
   Martin Berger
   Michael Sammler
   Microsoft, for contributions by Robert Norton-Wright and Nathaniel Wesley Filardo
   Muhammad Bilal Sakhawat
   Nathaniel Wesley Filardo
   Paul A. Clarke
   Peter Rugg
   Peter Sewell
   Philipp Tomsich
   Prashanth Mundkur
   Rafael Sene
   Rishiyur S. Nikhil (Bluespec, Inc.)
   Robert Norton-Wright
   Scott Johnson (Aril Inc.)
   Shaked Flur
   Thibaut Pérami
   Thomas Bauereiss
   VRULL GmbH, for contributions by its employees
   William McSpaddden
   Xinlai Wan

For a complete list of authors run this command:

    git shortlog --summary --numbered --email

All rights reserved.
```

Both, with identical text:

```text
Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions
are met:
1. Redistributions of source code must retain the above copyright
   notice, this list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in
   the documentation and/or other materials provided with the
   distribution.

THIS SOFTWARE IS PROVIDED BY THE AUTHOR AND CONTRIBUTORS ``AS IS''
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED
TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A
PARTICULAR PURPOSE ARE DISCLAIMED.  IN NO EVENT SHALL THE AUTHOR OR
CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF
USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND
ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT
OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF
SUCH DAMAGE.
```
