# Equivalence with multitape oracle Turing machines

[Machine definition](Robust/Classic.lean) · [Equivalence and degree theorem](Robust/ClassicDegrees.lean) · [VM and stacks](Robust/Equivalence.lean) · [Audit](Audit.lean)

Fix any two binary languages $X,D$. In the namespace `Robust.Classic`, Lean proves

```lean
theorem poly_iff_vm (X D : Lang) : Poly X D ↔ VM.Poly X D
theorem turing_iff_vm (X D : Lang) : Turing X D ↔ VM.Turing X D
```

The first equivalence concerns polynomial-time Turing reducibility and the second ordinary Turing reducibility. Each preserves the given oracle $D$, which may be noncomputable. These are equalities of **relations on languages**. A simulation can change the program and its clock exponent.

## What is being compared?

[Classic.lean](Robust/Classic.lean) gives a deterministic machine with a finite instruction table. Each work tape is two-way infinite over zero, one and blank. The input starts on tape zero. A program mentions finitely many tape addresses, all fixed in its instructions. Each instruction reads and branches, writes one symbol, moves one head one cell, jumps, emits one query bit, submits a query or halts. Submitting a query branches on the oracle bit and clears the separate query tape. Every instruction costs one step. Both positive and negative answers require an actual halt.

[Oracle.lean](Robust/Oracle.lean) defines the VM used in the degree argument. It can run a binary stack program or try two numbered verifiers on successively longer unary witnesses. Its outer clock counts stack steps or search rounds. On expiry a clocked computation returns false. In unbounded mode it must eventually halt on every input. We use $(|x|+2)^k$ as the family of clocks.

The common intermediate machine is a finite list of [binary stack instructions](Robust/Stack.lean). The polynomial predicate [`Stack.HaltsPoly`](Robust/StackBackCore.lean) requires a halt by the clock. This distinction matters for a VM program that loops forever on some negative inputs.

## 1. Between tapes and stacks

**Stacks to tapes.** Put each stack on a separate work tape, with its top under the head and only blanks to the left. To push, move left and write. To pop, write a blank and move right. An empty stack stays empty under a pop. To query a stack, scan to the right, emitting one bit per cell. At the first blank, move left until the blank before the stack and then right once. The head is now restored. Submit the query and push the answer. This also works if the destination is the source.

The query block takes $6m+8$ transitions on a stack of length $m$. After at most $t$ stack steps on input $x$, every stack has length at most $|x|+t$. Consequently [`StackSimulation.run_compile`](Robust/ClassicBack.lean) proves that if a stack computation returns $b$ within $t$ steps, its compiled tape program returns $b$ within

$$
t\bigl(6(|x|+t)+8\bigr)
$$

steps. For $t=(|x|+2)^k$ the exponent $2k+5$ suffices. The same compiler works for all oracles.

**Tapes to stacks.** Encode each side of a head as a list of cells, nearest first. Each cell uses a presence bit and a data bit. The head scans the first cell of the right list. Missing cells read as blanks. This represents blanks inside the visited region as well. Each work tape occupies a delimited field. The query buffer is stored in reverse order and reversed on submission.

For a fixed program $p$, [`step_size`](Robust/ClassicBounds.lean) gives a constant $c_p$ bounding the increase in encoded configuration size in one step. It accounts for jump targets and allocation of previously unused tapes. [`fp_tick`](Robust/ClassicStep.lean) implements one transition using the word operations below. A halted state stays fixed. Iterating this transition $t$ times, with $t$ in unary, uses states of size at most $16|x|+2tc_p+18$. Thus [`runFP`](Robust/ClassicRun.lean) gives a polynomial-time simulation on $(x,t)$ returning `none` or the actual answer.

For a polynomial decider, substitute its clock for $t$. For a total unbounded decider, try $t=0,1,\ldots$ until a bit appears. The monotonicity of completed runs makes every such bit correct. Compiling these two procedures gives `poly_to_stacks` and `turing_to_stacks`.

## 2. Why the word operations compile

[`Low.FP`](Robust/Feasible.lean) describes functions on encoded values. Words are binary, natural numbers unary, and a pair consists of a marked first field and the remaining second field. Iteration requires a polynomial bound on every intermediate state, including states before the final output.

[`FP.implements`](Robust/BlockCodeRealize.lean) is proved by induction on these operations. A block replaces a designated stack by its result and restores the other stacks, including its initially empty workspace. Composition runs two blocks in sequence. Pairing saves the input for the second block. In a loop the intermediate size bound controls the cost of every invocation of the step block. [BlockCodeCompiler.lean](Robust/BlockCodeCompiler.lean) assigns instruction addresses and proves the execution bound after linking.

Two consequences in [BlockCodeFP.lean](Robust/BlockCodeFP.lean) are used in both simulations. `FP.stack` produces a finite program halting within a polynomial clock. `FP.search` compiles a search through increasing unary arguments, given termination and correctness of every successful answer. The latter construction needs no polynomial bound on the first successful argument.

## 3. Between the VM and stacks

The inclusions from stacks to the VM are immediate from its raw mode. For the reverse inclusions we must implement the numbered verifiers. Their [semantics](Robust/Machine.lean) uses finite decision trees. Constructing the whole tree could take exponential time.

**Replay one path.** Given an answer string $h$, [`Tree.feed`](Robust/Feed.lean) returns either the final value and the unused suffix of $h$, or the first unanswered question. For example, if the first two questions on the path determined by the first bit are $q_0,q_1$, feeding $[1]$ identifies $q_1$. Feed $[1,D(q_1)]$ to advance again. Once a value has been reached, extra answers leave it unchanged.

A nested call may use another program as its oracle. Keep a private transcript for the inner call. When replay identifies a missing question, run the replacement program on that question using the outer transcript. If it blocks, propagate the missing outer question. If it answers, append the answer to the private transcript and replay. [SimOracle.lean](Robust/SimOracle.lean) proves this procedure correct for both a simulated stack program and a nested numbered verifier.

**Pay for replay.** At allowance $b>0$, let $r$ be the largest integer satisfying $(r+4)r+r+1\le b$. Recursive calls receive at most $r$. The inner tree has at most $r$ questions on each path, so it needs at most $r+1$ probes and $r$ calls to its replacement oracle. The [other instructions](Robust/SimBasic.lean) and the [bounded loop](Robust/SimLoop.lean) obey the same overall allowance. With $F(b)=16(b+1)^4$, [FeedFP.lean](Robust/FeedFP.lean) verifies

$$
(2r+7)(F(r)+1)\le F((r+4)r+r+1)\le F(b).
$$

Strong induction on $b$ now bounds the number of interpreter actions. An invalid instruction budget gives an immediate default. The encoded active frame has a separate quadratic bound in the size of the initial data. [`FP.recurse`](Robust/Recursive.lean) implements the pending calls on an explicit stack. The fourth power bounds interpreter actions only. Each action itself takes polynomial time. Together these facts prove [`Low.Sim.fp_feed`](Robust/Equivalence.lean).

**Finish the computation.** For a fixed verifier, start with an empty answer string. At each round use `feed` to find the next query, ask $D$ and append its answer. Pad after completion. The [path bound](Robust/EngineBound.lean) guarantees that the verifier's polynomial allowance suffices. [`decideAtFP`](Robust/FinishFP.lean) proves that the resulting bit agrees with the tree semantics.

By [`VM.poly_number`](Robust/Oracle.lean) every polynomial VM reduction has a single such verifier, including programs using the default on timeout. Compiling it by `FP.stack` turns that default into a halting negative answer. In the unbounded case a raw program already suffices for raw mode. For search mode [the normal form](Robust/Normal.lean) supplies two verifiers for which every successful round gives the right answer and some round succeeds on every input. Compile one round and apply `FP.search`. This proves both reverse inclusions.

## 4. Pass to degrees

[ClassicDegrees.lean](Robust/ClassicDegrees.lean) composes the equivalences through stacks. Equality of polynomial reducibility identifies the equivalence relation used to form the quotient and its induced order. Equality of ordinary reducibility transfers the language-level criterion. Interpreting the same [two-variable formula](Robust/Formula.lean) in that quotient gives `Classic.parameterFreeDefinability`.

There is also a checked comparison with [binary tapes with end blanks](Robust/TapeModel.lean). That convention permits a direct query of the right suffix. The translations [to stacks](Robust/Tapes.lean) and [from stacks](Robust/StackBack.lean) take at most four and three steps per source step respectively. The proof for three-symbol tapes charges separately for writing each query bit.

The main proof uses neither the alternative [`Stack.Compilation` premise](Compilation.md) nor a theorem about external machine libraries. [Audit.lean](Audit.lean) displays the definitions, inspects the theorem types and checks their axiom dependencies.
