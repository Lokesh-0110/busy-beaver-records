# A 140-state Turing machine that halts exactly when NF + Cantorian Sets is inconsistent

Two symbols, blank two-way infinite tape, start state 0. `machine.tm` lists: state, symbol read, symbol written, direction, next state. The only halting step is state 44 reading 0. The previous record was 141 states (R. Gutin, 30 December 2026).

The theory is New Foundations plus the Axiom of Cantorian Sets (NF+CS). This is not a statement about ZF or ZFC by itself.

The work builds directly on R. Gutin's machines (wlad-svennik/notes, folders `nf-fiber-bb143` and `fusion`). The 93-state core, the seven rules, the layout search method, the machine-level proof and the whole proof on the side of set theory are his, with E. Glazer for the companion work on NF. New here: another spelling of his seven rows, a layout for them with 47 decoder states where his 143 has 50, a different start, and the proofs that these changes are sound.

## Checked by Lean 4.35.0 (axioms: propext, Classical.choice, Quot.sound)
- `Fiber.file140`: this exact table, with the text of `machine.tm` inside the statement, has 140 states and one halting step. On a blank tape it halts iff first-order NF+CS proves a contradiction, and it runs forever iff NF+CS is consistent.
- `Fiber.verified140`: the same, and it halts iff ZFC plus "there is an n-Mahlo cardinal" is inconsistent for some n. The step between NF+CS and the Mahlo cardinals is the theorem of Gutin and Glazer, compiled again here.
- `FusionSearch.verified`: the part about the machine alone, which needs no Mathlib.

`sh verify.sh OUTDIR` is the short check: 112 modules, kernel replay, changed files refused, and an independent check of the table in Python. Log: `logs/short-check.log`.

`python3 full.py GUTIN OUTDIR` is the full check: 467 modules from source, then kernel replay of each one. GUTIN is the folder `nf-fiber-bb143` of a checkout of https://github.com/wlad-svennik/notes. His archive is not copied here. `gutin-files.sha256` pins the nine files used, and none of them is edited. Log: `logs/full-check.log`.

For the log in this folder the pinned Mathlib was compiled from its public source and passed in with `--prepared`. The path without that option, which downloads the prebuilt Mathlib, was not run. Mathlib's own files were compiled but not replayed.

## Rests on a paper argument
That NF+CS, if consistent, cannot prove this machine runs forever needs the step "runs forever, so NF+CS is consistent" inside NF+CS. That is not formalised here. So the same holds for the bound on the Busy Beaver value: NF+CS, if consistent, cannot prove the value of BB(140).

No outside expert has reviewed this.

## The program
Letters A, B, C, Z (Z is zero and C is never zero) are numbers, x y * is (x+y)(x+y+1)+2x and + adds one. The seven rows are in `word.txt`, 140 symbols, as many as in Gutin's 143-state program. They express the same seven rules in another spelling: every application is written with its two arguments in the other order, the rows are respelled to match, and the two objects compared in the first row are exchanged. `proof/MirRows.lean` and `proof/MirBase.lean` prove that this spelling gives the rules his model construction needs. `Fiber.algebra_symmetric` proves the one extra fact it needs about his models in the other direction.

## Credit
Found by Lokesh, working with an AI assistant. Built on R. Gutin's machines and proofs, and on the companion work of R. Gutin and E. Glazer, as described above.

## Files here
`machine.tm` is the table and `word.txt` the program. `nfcs-140-full.zip` holds the proofs, the logs, `verify.sh` and `full.py`, which the text above refers to.
