# A 143-state Turing machine whose halting is equivalent to an inconsistency in ZF

Two symbols, blank two-way infinite tape, start state 0. `machine.tm` lists: state, symbol read, symbol written, direction, next state. The only halting step is state 44 reading 0. The previous record was 145 states (R. Gutin, 21 December 2026).

This work builds directly on Gutin's Fusion machines (wlad-svennik/notes, `fusion`): the 93-state core, the layout search, the machine-level proof and the ZF interpretation are his. New here: the seven-row axiom program in `word.txt` (his has eight rows), its proof of strength, the matching converse model, and the layout.

## What is checked by Lean 4.35.0
Only the axioms propext, Classical.choice and Quot.sound are used.
- `FusionModel.literal_iff`: this exact table halts on a blank tape iff ZF proves a contradiction.
- `FusionModel.from_nonhalt`: if it never halts, ZF has a model.
- `FusionModel.runs_forever`: it never halts (uses foundations stronger than ZF).
- `FusionModel.verified143`: ties these to the bytes of `machine.tm` and `word.txt`.

Run `sh verify.sh OUTDIR JOBS`. It repeats the independent Python checks, rebuilds every module and replays them with leanchecker.

## What rests on a paper argument
That ZFC cannot prove the machine never halts also needs the step "never halts => ZF has a model" to be provable inside ZFC. The construction uses a countable algebra of names, one maximal congruence built along an enumeration, and definable maps, all available in ZFC. That remark is not itself formalised. No outside expert has reviewed this yet.

## The seven rows
Write xy for "x applied to y", [x,y] for the pair name, Q(c)=[c,0], H(a)=a0, D(c,b,t)=0[b,[t,c]], T(w,y)=0[y,w], c>0 throughout.
1. [a,c]b ~ [ab,cb]
2. b~c |- a ~ D(c,b,a)
3. (ac)b ~ a(cb)
4. c~a, b~a |- b~c
5. D(c,b,ac) ~ D(c,b,((aH(a))a)b)   (the choice row is folded in here; Gutin's program has it as a row of its own)
6. (0[b,c])v ~ T(s,v), with v=T(T(Q(c),a),b), s=T(Q(c),Q([b,c]))
7. b~c |- Q(c)a ~ [b,a]   (a>0)

## Main new steps in the strength proof (`proof-model/Core.lean`, `Names.lean`, `Alg.lean`)
Folding the choice row removes the projections the older proof relied on. They are recovered in this order: three separated codes give interpolation between any two points; a represented injection missing one default value gives one-point edits; storage gives two-entry tables, hence two maps jointly onto all pairs; a case split on gate defaults then gives an injective represented pairing.

## Credit
Found by Lokesh, working with an AI assistant. Built on R. Gutin's Fusion machines, as described above. No outside expert has reviewed it yet.

## Files here
`machine.tm` is the table and `word.txt` the program. `zf-143-full.zip` holds the proofs, the source and `verify.sh`, which the text above refers to.
