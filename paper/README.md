# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/cert/check_barriers.py` | Deterministic barrier verifier for E3 and E4 outside-Lean certificates. | Section 6 | not run for this page |
| `paper/compute.py` | Hermetic computation script for Hadwiger--Nelson Fractional. | Sections 2, 3, 4, 6 | 23 s |
| `paper/figures/make_figures.py` | Generate all four print-ready (300 DPI) figures for the Hadwiger-Nelson fractional chromatic number paper. | Section 6 | 10 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `cert/check_barriers.out`.
The timed runs used Python 3.11.2.
The Python import scan found PIL, matplotlib, numpy.

Left out, because the drawing script runs but does not write it the same again: `figures/figures.out`. No statement of the paper rests on it.

These files belong to the edition 2026-12-29-v8 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `98ef1253ad064eb3b1d7508fcc3d100e23187b3ff4ea0d7e6802c3607aa1c5be`; of this copy: `3bffb61a7b16d0db92f6f38c8c519bda538ae24eb41927d0dc4d85f1bbeb6ca2`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
