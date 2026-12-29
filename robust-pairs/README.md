# From small numbers to polynomial-time degrees

**R. Gutin** · Research draft · 29 December 2026

[Proofs for polynomial-time degrees](Degrees.md) · [Proofs for elementary growth](Growth.md) · [Collected PDF](FromCutsToDegrees.pdf) · [Lean formalisation](lean/README.md) · [Polynomial and elementary degrees are not isomorphic](separation/README.md)

Suppose I can tell you how to write down a number. Can I tell you how to write down **every smaller number**?

Take a tower of twos of height $d$. The recipe fits in one line, given $d$. Ask me for the number halfway up the interval below that tower and I can still oblige. Ask me to describe an *arbitrary* point in the interval and the size of the interval begins to matter.

That difference suggested a way of thinking about feasibility in Quine's New Foundations. The conjectural analogy was

$$
\big(\mathrm{NF}+\neg\mathrm{AxCount}\big) : \text{elementary growth rates}
\quad::\quad
\text{general topology} : \text{computability}.
$$

Topology lets us reason about what a computation can observe while forgetting how to implement the observation. Could NF let us reason about feasible sizes while forgetting the precise growth bounds? Pursuing that question led to a way to recover **ordinary Turing reducibility from the order of polynomial-time Turing degrees**. The proof of this result uses classical logic and no assumptions about NF.

## A small number and a small description

In a model of NF let $T$ take the cardinality of a set to the cardinality of its collection of singletons. On the internal natural numbers, $T$ acts as an automorphism of arithmetic. The Axiom of Counting says it fixes every number. When counting fails, the following distinction matters.

- A number $n$ is **Cantorian** if $T(n)=n$.
- It is **strongly Cantorian** (SC) if $T(j)=j$ for every $j\le n$.

Write $I$ for the initial segment of SC numbers. Call a Cantorian number outside $I$ *merely Cantorian*. If a standard arithmetic formula with parameters from $I$ singles out a number, then $T$ must fix that number. It fixes all the parameters, so the transformed answer satisfies the same formula. This gives one precise direction to the idea of a small description. In particular a non-Cantorian number has no description of this kind. This argument gives no converse or bound on the number of symbols.

Why should *elementary* growth enter the picture? If $b$ is small, every bit position below $b$ is fixed. Every number less than $2^b$ is determined by its values at those positions. So the entire interval below $2^b$ is fixed, and the endpoint is fixed too. We can repeat this argument three times, a hundred times, or any fixed standard number of times.

Now let the height itself be the input. Put $H(0)=1$ and $H(d+1)=2^{H(d)}$. For $d\in I$, the recipe still fixes $H(d)$. Can the tower be merely Cantorian?

**Yes, assuming NF is consistent.** In some model there is a small $d$ for which $H(d)$ is fixed and some smaller number moves. There is no first step where smallness fails. If the next step fails, the previous step already failed. The apparent paradox comes from trying to induct on membership of an external cut.

[The growth note](Growth.md) proves this and, under the same assumption, an exact machine characterisation. A language is in ELEMENTARY precisely when it has an ordinary decider which, in every model of $\mathrm{NF}+\neg\mathrm{AxCount}$, halts in SC time on all inputs of SC length. This tests the **time** taken to produce an answer. Every decision problem has one-bit answers.

## What can be witnessed?

Watch a stream of bits. A single $1$ is enough to settle the question “does a $1$ ever appear?” in the affirmative. After a million zeros, either answer is still possible. This familiar example explains why a semidecidable property of streams is open. To go back from openness to an algorithm, one needs an effective way to find the witnessing prefixes. See [Escardó on observation and semidecision](https://martinescardo.github.io/papers/syntop.pdf). A continuous function pulls open sets back to open sets. Likewise, to observe a property of a program's output, we can run the observer on the output as it arrives.

Try replacing “finite” by “small”. On streams indexed by the model's natural numbers, let a basic neighbourhood fix a prefix of length in $I$. Then

$$
U=\{X:\exists t\in I\ \ X(t)=1\}
$$

is open. A witness $t$ settles membership throughout a neighbourhood of length $t+1$. Its complement is not open at the zero stream. The same argument works for a witness verified by looking within an SC prefix. If two tests succeed with prefix lengths $a$ and $b$, then $\max(a,b)$ suffices to witness their conjunction. For a disjunction, the successful side alone suffices. Bounding the witness alone puts no restriction on what a verifier might read.

There is a limit to the analogy. In a countable model, take the traces on $I$ of internally coded binary words of some fixed length outside $I$. This is a countable space. After any allowed prefix we can flip the next bit, so no point is isolated. Singletons are closed, and the space is a countable union of nowhere dense sets. **Baire's theorem can fail in this space.** The choice of space will matter later.

## A cut can cross only one block

The first application was to delayed diagonalisation. Imagine a long computation partitioned into consecutive blocks. At most one block can have a point inside the cut and another outside. If a red block straddles the cut, any earlier blue block has already finished.

The tempting conclusion is that the blue side is easy to simulate. There is a catch. Finishing a block of input lengths does not mean we have computed the answers at those lengths. So make the computation **write down the answers before it changes sides**. Colour some lengths red, leave lengths blank while recording all red answers, then do the same for blue. Blank lengths get a trivial answer.

Now replace the cut by the ordinary stopping time $t=\max(|x|,|y|)$. Replay just the first $t+1$ steps. At most one colour can still owe answers. On the other side we can answer the query from the record or by default. The search in each coloured block makes the corresponding language defeat another polynomial-time machine.

This recovers an old idea in the work of [Landweber, Lipton and Robertson](https://doi.org/10.1016/0304-3975(81)90069-4), [Chew and Machtey](https://docs.lib.purdue.edu/cstech/241/) and [Ambos-Spies](https://doi.org/10.1016/S0019-9958(85)80020-6). The usual conclusion is that the two hard languages form a minimal pair. Anything decidable in polynomial time with either oracle separately is already in P. The construction gave more information than that conclusion used. What exactly follows if a polynomial-time algorithm, given arbitrary $x,y$, can answer **either** $A(x)$ **or** $B(y)$, with a tag saying which?

## Getting the algorithm back

Suppose two machines decide the same language, one using $A$ and the other $B$. Both may use a shared oracle $Z$. Run them together. Whenever both wait for private answers, the choice algorithm advances at least one. The first to finish gives the answer. Thus

$$
\mathsf P^{A\oplus Z}\cap\mathsf P^{B\oplus Z}=\mathsf P^Z
\qquad\text{for every }Z.
$$

The difficult direction starts with this identity. It promises an algorithm for each $Z$, and those algorithms could all be different. How do we get one algorithm that works on every pair of inputs?

Here the open-set intuition returns. Let the shared oracle carry a sequence of pairs $(x_n,y_n)$ together with the parity of the two correct answers in each pair. Either private oracle now suffices to recover the first answer. A **mistake** by a proposed shared-oracle machine has a finite witness. We use the ordinary product of *all* valid record sequences, so Baire's theorem applies. One machine must succeed on a whole neighbourhood.

Beyond its fixed prefix we can insert our own pair and try both parities. If the two outputs agree we know the first answer. If they disagree we know the second. For example, suppose parity zero gives output zero and parity one gives output one. Whichever run is correct, the first answer then equals the true parity. So the second answer is zero. Even unary shared oracles suffice.

## Why four colours?

Suppose neither language is in P. The choice algorithm makes both decidable. Fix $x$ and keep trying $y$ until the algorithm answers $A(x)$. If it never did, that fixed $x$ would give a polynomial-time algorithm for $B$.

For the converse we want to recover a whole decidable language, so we cannot afford to leave blank lengths. Cycle through four colours. Record the preceding block while already colouring the next. At any stopping time only two adjacent colours can owe answers. Each opposite pair therefore admits a choice algorithm. Together the four parts retain every bit of the original language.

[The degree note](Degrees.md) turns this into a first-order definition, without parameters, answering the broad definability question raised by [Shore and Slaman in 1992](https://doi.org/10.1016/0304-3975(92)90078-T), p. 283. It also explains why a single pair cannot always suffice.

In the growth theorem the cut carries mathematical information about the rate of growth. In the degree theorem it suggested where to stop a computation and what evidence must survive that stop. The polynomial bound comes from charging for every step of the replay.

## Status and provenance

These are research drafts and have not been peer reviewed. The [Lean development](lean/README.md) proves the degree theorem for deterministic multitape oracle Turing machines and [checks both directions of the machine equivalence](lean/MachineModel.md). The growth argument remains unformalised. The idea of using the strongly Cantorian cut to study growth and the comparison with topology are R. Gutin's. ChatGPT contributed to the mathematical arguments, literature search and writing. The notes make no claim of priority. In particular, the bare existence of two hard search problems with an easy meet already appears in substance in [Ben-David and Ebtehaj, p. 10](https://arxiv.org/pdf/2611.25046#page=10).
