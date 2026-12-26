# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic verification and table-emission script for `schur-mixed-unitary-rank-odd-prime`. | Sections 1, 4, 5, 8 | 1 s |
| `paper/figures/make_discovery_architecture.py` | Generate Section 1 Discovery & Proof Architecture schematic. | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide hero banner for `schur-mixed-unitary-rank-odd-prime`. | not named in the text | 2 s |
| `paper/figures/make_simplex_and_spectrum.py` | Generate body figure: p = 3 simplex rank strata and real-span singular-value cliff. | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-21-v4 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `f6262bdde8eb5d2109f2ec99efb32c4107a4e9aa2b812ae5c5f28daf842f3ec4`; of this copy: `99ebfc04af00da2595b4f286e7fbb072fc7d20497a5e1884ec2519ebf7811fa7`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
