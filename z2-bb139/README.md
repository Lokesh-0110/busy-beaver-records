# A 139-state Turing machine that halts exactly when second-order arithmetic (Z2) is inconsistent

Two symbols, blank two-way infinite tape, start state 0. `machine.tm` lists: state, symbol read, symbol written, direction, next state. The only halting step is state 44 reading 0. The previous record was 141 states (R. Gutin, 21 December 2026).

This is about second-order arithmetic, not ZF or ZFC.

The public wiki notes that Gutin's 130-state NF machine also covers PA and Z2 if NF is consistent. The 139 here needs no assumption about NF.

The work builds directly on R. Gutin's Fusion machines (wlad-svennik/notes, folder `fusion`): the 93-state core, the layout search method, the machine-level proof and the arithmetic interpretation (`Iteration`, `Arithmetic`, `ArithSyntax`, `Interpret`, `Paths`, all byte-identical) are his. New here: a seven-row axiom program with 129 symbols (his has eight rows and 139), its proof of strength, the matching converse model and the layout.

## A conditional bound for Peano arithmetic (paper argument, not checked in Lean)
If Z2 is consistent, the 139 also bounds PA: PA cannot prove the value of BB(139). Z2 extends PA, and PA proves "if Z2 is consistent, so is PA". If PA proved the value, it would prove that this machine runs forever, then, by the same unformalised step as below carried out inside PA, Con(Z2) and so Con(PA), which Goedel rules out.

The assumption Con(Z2) is needed. The machine halts exactly when Z2 is inconsistent, not PA, so if Z2 were inconsistent the machine would halt, PA could confirm that, and nothing would follow about PA. Gutin's 140-state PA machine needs only Con(PA). The 139 is therefore a smaller number under a stronger assumption and does not replace his 140 as a bound that assumes only Con(PA).

## Checked by Lean 4.35.0 (axioms: propext, Classical.choice, Quot.sound)
- `FusionModel.literal_iff`: this exact table halts on a blank tape iff Z2 proves a contradiction.
- `FusionModel.from_nonhalt`: if it never halts, Z2 has a model.
- `FusionModel.runs_forever`: it never halts (uses Lean's foundations).
- `FusionModel.verified139`: ties these to the bytes of `machine.tm` and `word.txt`.

`sh verify.sh OUTDIR JOBS` repeats the Python checks, rebuilds every module and replays them with leanchecker. Log: `checks/full-clean-run.log`. Route check: `checks/z2-139.log`.

## Rests on a paper argument
That Z2 cannot prove the machine runs forever needs the step "runs forever, so Z2 has a model" inside a weak theory. That is not formalised here. No outside expert has reviewed this.

## The seven rows
xy is x applied to y, [x,y] the pair name, Q(c)=[0,c], H(a)=a0, T(w,y)=0[w,y], D(c,b,t)=T([c,t],b), c>0 throughout.
1. (ac)b ~ a(cb)
2. b~c |- a ~ D(c,b,a)
3. D(c,b,(a(H(a)a))c) ~ D(c,b,ab)   (the choice row is folded in here)
4. b~c, a~c |- b~a
5. c(T(Q(c),b)) ~ T(Q(c),T(Q(c),b))
6. [cb,ab] ~ [c,a]b
7. b~c |- Q(c)a ~ [a,b]   (a>0)

## Credit
Found by Lokesh, working with an AI assistant. Built on R. Gutin's Fusion machines, as described above. No outside expert has reviewed it yet.

## Files here
`machine.tm` is the table and `word.txt` the program. `z2-139-full.zip` holds the proofs, the source and `verify.sh`, which the text above refers to.
