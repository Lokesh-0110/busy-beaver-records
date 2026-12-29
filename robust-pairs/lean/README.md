# Defining Turing reducibility in the polynomial-time degrees

[Degree argument](../Degrees.md) · [Statement in Lean](Robust/Definability.lean) · [Machine model](MachineModel.md) · [Audit](Audit.lean)

**Lean checks the full definability theorem for the explicit oracle machine in [Oracle.lean](Robust/Oracle.lean).** The main theorem has no compiler or adequacy hypothesis. The [comparison with a conventional multitape oracle machine](MachineModel.md) is a paper argument.

## What is defined?

Work with all binary languages. Let $x,d$ be polynomial-time Turing degrees. For a candidate pair $a,c$ put

$$
K_d(a,c) \equiv \forall z,w\;((d\le z\land w\le (a\vee z)\land w\le (c\vee z))\to w\le z),
$$

where $a\vee z$ and $c\vee z$ are joins. The definition says that either $x\le d$ or there are four degrees $a,b,c,e$ strictly above $d$ such that

$$
x\vee d=a\vee b\vee c\vee e,\qquad K_d(a,c),\qquad K_d(b,e).
$$

The two pairs are opposite colours in a four-colour split of a language. A computation may still be waiting for answers from the current and preceding blocks. Those blocks have adjacent colours. For either opposite pair we can therefore answer at least one of two independent questions.

[Formula.lean](Robust/Formula.lean) gives two actual expressions. The pure order formula `parameterFree : Formula (Fin 2)` has no syntax for a named degree. It eliminates joins using upper bounds. With join allowed, `joinFormula` has a quantifier-free matrix with prefix $\exists^4\forall^2$. [Degrees.lean](Robust/Degrees.lean) constructs the quotient by mutual reducibility and interprets these expressions there.

## Main theorem

In namespace `Robust.VM`, [Definability.lean](Robust/Definability.lean) proves

```lean
theorem onRepresentatives (X D : Lang) :
    parameterFree.Holds degrees.le (bindTwo (degrees.deg X) (degrees.deg D)) ↔ Turing X D

theorem parameterFreeDefinability (x d : Degree) :
    parameterFree.Holds degrees.le (bindTwo x d) ↔ degrees.descend Turing x d
```

Here `degrees` quotients languages by mutual `Poly` reducibility. Both `Poly` and `Turing` are defined directly by executions of the same programs. The difference is where the time bound goes.

```lean
def Poly (X D : Lang) : Prop :=
  ∃ (p : Program) (k : Nat), ∀ w, (p.run D w (clock k w)).getD false = X w

def Turing (X D : Lang) : Prop :=
  ∃ p : Program, ∀ w, ∃ t, p.run D w t = some (X w)
```

The clock is $(|w|+2)^k$. A program is a raw binary stack machine or a controller trying two numbered, polynomially clocked oracle programs on successively longer unary witnesses. In controller mode the outer clock counts rounds. [MachineModel.md](MachineModel.md) explains why a polynomial bound on rounds suffices.

- `representatives` verifies independence of the choice of representatives.
- `withJoin` verifies the shorter formula and `recursive` defines the recursive degrees by binding the least degree.
- `exists_definition` explicitly quantifies a single formula before both languages.

## Reading the proof

| Step | Source and result |
| --- | --- |
| A mistake persists on a finite prefix. Some machine works on a whole cylinder. | [Baire](Robust/Baire.lean) · `cylinder` |
| Run that machine twice with proposed parities 0 and 1. Agreement gives the left answer, disagreement the right. | [Parity](Robust/Parity.lean) · `uniform` |
| Simulate two adaptive computations, advancing at least one at each round. | [Dialog](Robust/Dialog.lean) · `race_correct` and [Parallel](Robust/Parallel.lean) · `Fast.parallel` |
| Relate a selector to the robust common-lower-bound condition. Search for a partner that forces a specified answer. | [Reduction](Robust/Reduction.lean) · [Extract](Robust/Extract.lean) · `pair_recursive` |
| Schedule diagonal witnesses, recover the union and choose between opposite colours. | [Blocks](Robust/Blocks.lean) · [Diagonal](Robust/Diagonal.lean) · [Split](Robust/Split.lean) |
| Combine both implications, then pass to degrees. | [Main](Robust/Main.lean) · `choice_iff`, `criterion`, `definability` |
| Connect certificates, unary search and the machine semantics. | [Unbounded](Robust/Unbounded.lean) · [Normal](Robust/Normal.lean) · [Restart](Robust/Restart.lean) · [Oracle](Robust/Oracle.lean) |
| Give every program used in the proof a number and a polynomial clock. | [Machine](Robust/Machine.lean) · [Compiler](Robust/Compiler.lean) · `VM.compile`, `VM.complete`, `VM.adequate` |

[Main.lean](Robust/Main.lean) proves a general theorem about an adequate numbering. The proof of `VM.adequate` discharges that hypothesis. In particular the numbering handles bounded simulation of its own programs.

An earlier [compilation route](Robust/Result.lean) is also included. Its hypothesis `Robust.Stack.Compilation` remains [proved only on paper](Compilation.md). The main theorem in `Robust.VM` does not use that hypothesis.

The argument uses ordinary classical mathematics. It does not depend on NF. For the main theorem the shared oracle can be arbitrary, so the formal proof places a padded pair of words on the input and reads an activation flag and a parity bit from the shared oracle. The stronger tally-oracle refinement and the separate result about total search problems in the written note are outside this formalisation.

## Reproduce

With Elan installed, run from this directory

```sh
./verify.sh
```

The project pins Lean 4.19.0 and has no external package dependencies. The script builds the library and runs `lake env lean --trust=0 -DwarningAsError=true Audit.lean`. The audit prints the hypotheses and checks examples, including the distinction between a clocked default answer and an unfinished simulation. It rejects dependencies of the main results on axioms outside `propext`, `Classical.choice` and `Quot.sound`. Check the theorem types too. The earlier stack result has an explicit premise, which cannot be detected by inspecting axiom lists alone.

Companion to R. Gutin's research note. ChatGPT assisted with the proof and Lean formalisation.
