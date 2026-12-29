# A 147-state machine for Zermelo set theory (Z)

`machine.tm`: 147 states, 2 symbols, blank start in state 0, one halting move. The wiki page (stored copy 28 Dec 2026, 19:30 UTC) lists 150 for this theory (R. Gutin, 22 Dec 2026). This result assumes only that Z is consistent, like that one.

## In Lean (4.35.0, no Mathlib, axioms propext / Classical.choice / Quot.sound only)
`FusionModel.verified147` in proof-model/Converse.lean:
- The table in machine.tm and the rows in word.txt are the ones checked, byte for byte.
- It halts exactly when the eight rows prove 0 ~ 1, and exactly when Z has a refutation.
- If it never halts, there is a structure satisfying every axiom of Z (`from_nonhalt`). This is the direction with real content.
- It never halts (`runs_forever`; Lean's own type theory is the background here).
## On paper only (PROOF.md)
- The same two directions with weaker means: Z itself proves "never halts -> Con(Z)", and Con(Z) alone gives "never halts". The second uses a published theorem of A. R. D. Mathias.
No human expert has reviewed it.

## Credit
Found by Lokesh, working with an AI assistant. The machine architecture, the 93-state engine, the calculus and the graph construction are R. Gutin's (wlad-svennik/notes, folders z-bb150 and fusion). New: the number for a table name is [x,0] instead of [0,x], and the guard a > 0 sits on another row. That makes two rules overlap. The model of the rules needs a changed reader and tables with one more entry (PROOF.md, section 3). It saves decoder states.

Rebuild and check: `sh verify.sh OUTDIR 4`. It also changes one byte of the table and of the word and requires Lean to reject both.

## Files here
`machine.tm` is the table and `word.txt` the program. `z-147-full.zip` holds the proofs, PROOF.md, the source and `verify.sh`, which the text above refers to.
