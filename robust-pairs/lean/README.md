# Defining Turing reducibility in the polynomial-time degrees

[Degree argument](../Degrees.md) · [Statement in Lean](Robust/Result.lean) · [Machine compilation](Compilation.md) · [Audit](Audit.lean)

**Status.** Lean checks the degree argument conditional on one machine compilation lemma. The lemma remains open in this development. In particular the build does not give an unconditional verification from stack instructions alone.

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

## The theorem and its hypothesis

In namespace `Robust.Stack`, [Result.lean](Robust/Result.lean) proves

```lean
theorem onRepresentatives (compile : Compilation) (X D : Lang) :
    parameterFree.Holds (degrees compile).le
      (bindTwo ((degrees compile).deg X) ((degrees compile).deg D)) ↔ Restart X D
```

Here `degrees compile` is the quotient for **clocked** programs. `Restart X D` requires a **single unclocked** program which halts with the correct answer on every input using oracle $D$. Both use [the same interpreter](Robust/Restart.lean). A program is either a raw stack machine or a controller which tries two clocked stack machines on growing unary witnesses. A clock bounds raw instructions or controller rounds, respectively. With a fixed polynomial number of rounds, all inner clocks are polynomial in the original input size.

- `parameterFreeDefinability` states the result on the quotient. `representatives` proves independence of the chosen representatives.
- `withJoin` verifies the shorter formula. `recursive` defines the recursive degrees by binding the least degree.
- [Concrete.lean](Robust/Concrete.lean) also gives `native_definability` for raw polynomial stack degrees, using the two-verifier search normal form for unbounded computation. `Turing` in that file denotes the narrower *syntax* with only raw stack programs. Lean proves the inclusion from raw unclocked programs to the controller model. It does not compile the unbounded controller back into raw instructions.

The one hypothesis in these concrete definability results is

```lean
def Compilation : Prop :=
  ∀ {X D : Lang}, Fast machines D X → Poly X D
```

Here `Fast` is an inductive collection of programs, and `Poly` requires a raw stack program number and a polynomial clock. Lean proves the reverse implication `poly_fast`, correctness of the numbered simulator and polynomial data-size bounds. The [compilation note](Compilation.md) explains the remaining direction on paper. This hypothesis concerns implementation and supplies no facts about the order of degrees.

## Reading the proof

| Step | Source and result |
| --- | --- |
| A mistake persists on a finite prefix. Some machine works on a whole cylinder. | [Baire](Robust/Baire.lean) · `cylinder` |
| Run that machine twice with proposed parities 0 and 1. Agreement gives the left answer, disagreement the right. | [Parity](Robust/Parity.lean) · `uniform` |
| Simulate two adaptive computations, advancing at least one at each round. | [Dialog](Robust/Dialog.lean) · `race_correct` and [Parallel](Robust/Parallel.lean) · `Fast.parallel` |
| Relate a selector to the robust common-lower-bound condition. Search for a partner that forces a specified answer. | [Reduction](Robust/Reduction.lean) · [Extract](Robust/Extract.lean) · `pair_recursive` |
| Schedule diagonal witnesses, recover the union and choose between opposite colours. | [Blocks](Robust/Blocks.lean) · [Diagonal](Robust/Diagonal.lean) · [Split](Robust/Split.lean) |
| Combine both implications, then pass to degrees. | [Main](Robust/Main.lean) · `choice_iff`, `criterion`, `definability` |
| Connect certificates, unary search and the machine semantics. | [Unbounded](Robust/Unbounded.lean) · [Normal](Robust/Normal.lean) · [Concrete](Robust/Concrete.lean) · [Restart](Robust/Restart.lean) |

The argument uses ordinary classical mathematics. It does not depend on NF. For the main theorem the shared oracle can be arbitrary, so the formal proof places a padded pair of words on the input and reads an activation flag and a parity bit from the shared oracle. The stronger tally-oracle refinement and the separate result about total search problems in the written note are outside this formalisation.

## Reproduce

With Elan installed, run from this directory

```sh
./verify.sh
```

The project pins Lean 4.19.0 and has no external package dependencies. The script builds the library and runs `lake env lean --trust=0 -DwarningAsError=true Audit.lean`. The audit prints the hypotheses and checks examples, including the distinction between a clocked default answer and an unfinished simulation. It rejects dependencies of the main results on axioms outside `propext`, `Classical.choice` and `Quot.sound`. The compiler premise is visible in the theorem types. Axiom lists alone cannot detect an explicit premise.

Companion to R. Gutin's research note. ChatGPT assisted with the proof and Lean formalisation.
