# The polynomial-time and elementary-time Turing degrees are not isomorphic

**R. Gutin** · Lean 4.19.0 · 29 December 2026

[Main theorem](Separation.lean) · [Polynomial-time machines](../lean/Robust/Classic.lean) · [Elementary-time machines](Separation/Tapes.lean) · [Axiom audit](Audit.lean)

This gives a negative answer to [Question 3.1 of Mytilinaios and Slaman, *Differences Between Resource Bounded Degree Structures*](https://math.berkeley.edu/~slaman/papers/mem_tas.pdf#page=11). It concerns **all binary languages**, including undecidable ones. Whether the two orders satisfy the same first-order sentences is a separate question.

The [countable-image theorem](CountableImage.md) applies to every binary join homomorphism from elementary to polynomial degrees that has a Borel lift. Its image has a greatest element and is countable. The bound is sharp. Run `./verify-image.sh` to check both results.

## Statement

In the namespace `Robust.Classic`, the last theorem in [Separation.lean](Separation.lean) is

```lean
theorem polynomial_not_isomorphic_elementary :
    ¬ ∃ f : Classic.Degree → ElementaryDegree,
      (∀ y, ∃ x, f x = y) ∧
      ∀ x y, elementaryDegrees.le (f x) (f y) ↔ degrees.le x y
```

Both types are quotients by mutual reducibility. A map preserving and reflecting the order is injective by antisymmetry. The proposed map is otherwise arbitrary, with no effectiveness or measurability requirement.

Both relations use the same deterministic multitape oracle Turing machines with a separate query tape. Each instruction emits at most one query bit. The query instruction reads the oracle answer and clears the buffer. A single program must halt with the correct output on every input. For input length $s$, the polynomial clock is $(s+2)^k$. The elementary clock is $T_k(s)$ with

$$
T_0(s)=s+2,\qquad T_{k+1}(s)=2^{T_k(s)}.
$$

The program and $k$ may depend on the reduction. Both are fixed across inputs.

## Check the proof

Keep the neighbouring [lean](../lean) directory in place. From the root of the notes repository run

```sh
cd robust-pairs/separation
./verify.sh
```

The only Lake dependency is the local `robust` project. The script checks the sources for proof placeholders, builds the development and runs the audit with `--trust=0`. The audit rejects any dependency of the final theorem outside `propext`, `Classical.choice` and `Quot.sound`.

## Where the contradiction comes from

Imagine storing a block of $M$ arbitrary bits of $X$ in a message of $m<M$ bits. Someone asks to see a single bit of their choice. Two different blocks give the same message. Asking about a position where they differ defeats the scheme.

An order isomorphism would give exactly such a scheme. Work in the direction from elementary to polynomial degrees, taking the inverse if necessary. Write $+$ for bitwise XOR, $S$ for the left shift, and $F$ for an image representative.

1. **Get a Borel representative.** [Iso.lift](Separation/Lift.lean) derives this from the isomorphism. Independent columns give a countable list of Borel guesses. Generic meet identities let a single guess describe a whole sequence of degrees. Comparing a sequence with a translate in a free row turns this into a Borel test for the correct image degree. The labels in this argument carry the discrete topology. The final category quantifier ranges over sequences of ordinary Cantor reals.
2. **Fix two polynomial programs.** By preservation of joins and Baire category, on a comeager subset of a cylinder rectangle there are fixed programs $P,Q$ satisfying

   $$
   F(SG+H)=P(F(G),F(H)),\qquad
   F(G)=Q(F(SG+H),F(G+SG+H)).
   $$

   For $a(T)=F(G+T)$ and $W=ST+v$, [two translations](Separation/Transport.lean) give

   $$
   a(W)=Q(P(a(T),F(H+v)), F(G+SG+H)).
   $$

   The translations must preserve the fixed prefixes. This is why the masks begin with a run of zeroes.
3. **Read a stream.** Fibres of $F$ are countable. Hence on some two smaller cylinders one fixed output bit generically takes opposite values. Encode a stream $Z$ in blocks, using zero and the XOR of the two prefixes. This exposes the first bit of $Z$. The two programs above delete a block in a fixed number of steps. [Iterate.lean](Separation/Iterate.lean) bounds how much agreement suffices to infer equality of the bit at position $n$.
4. **Choose the address.** Put $L(t)=2^{2^{2^t}}$. At index $n$, let $Y$ select the last position carrying a one in the block starting at $n$ of length $M=L(2^n)$, defaulting to its first position. Return the bit of $X$ at that position. [EQuery.lean](Separation/EQuery.lean) implements the operation in elementary time. The last-one selector keeps the proof of addressability short.
5. **Count.** Each polynomial program costs a constant increment in the argument of $L$. Including initialisation, the bit at $n$ is determined by $m=L(K+nC)$ initial bits of $F(X)$ once the other inputs are fixed. Choose $n$ beyond the cylinder prefixes with $M>m$. [Counting.lean](Separation/Counting.lean) supplies countable families of XOR translations varying the block of $X$ and the selector in $Y$. [Contradiction.lean](Separation/Contradiction.lean) intersects all the translated comeager sets before choosing a point. Two blocks share the short message, and one choice of $Y$ exposes a differing bit.

## Proof dependencies

- [Category.lean](Separation/Category.lean) proves the Baire category and Borel quantification lemmas used in the lift.
- [TimeUse.lean](Separation/TimeUse.lean) derives the polynomial query bound from individual machine instructions.
- [EF.lean](Separation/EF.lean), [ECompile.lean](Separation/ECompile.lean) and [EClock.lean](Separation/EClock.lean) extend the existing word compiler with elementary bounds on intermediate states. The compiler produces actual halting tape programs.
- [Enumeration.lean](Separation/Enumeration.lean) enumerates total clocked functionals. Timeouts default to false in the enumeration. Bounded simulation with that default compiles to a program that halts. [Standard.lean](Separation/Standard.lean) proves the resulting relations agree with the two halting definitions.
- [Separation.lean](Separation.lean) proves the abstract separation, instantiates it and transports the conclusion to the quotient orders of binary languages.

The shift argument adapts Bjørn Kjos-Hanssen’s [work on the truth-table degrees](https://arxiv.org/abs/2610.16059). The lifting argument adapts the method in [TT_RIGIDITY.md](https://github.com/bjoernkjoshanssen/tt-auto/blob/main/TT_RIGIDITY.md) to two different reducibilities. The argument and formalisation were developed with AI assistance. No priority claim is made.
