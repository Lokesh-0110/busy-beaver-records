# Comparing the oracle machine with ordinary Turing machines

[Main theorem](Robust/Definability.lean) · [Programs](Robust/Oracle.lean) · [Numbered interpreter](Robust/Machine.lean) · [Compiler theorem](Robust/Compiler.lean)

The formal development chooses a machine model and proves the theorem for that model. This page gives the mathematical comparison with deterministic multitape oracle machines. **The translations to and from a separate tape machine have not been formalised.** The Lean results cited below specify the parts of the comparison that have been checked.

## Programs

The input and each oracle query are finite binary words. An oracle is an arbitrary function from words to bits. The same two kinds of finite programs are available with or without an outer clock.

1. A raw program is a finite list of instructions on binary stacks. One instruction tests, pops, pushes, jumps, queries a stack as a word, or halts. Initially only the input stack is occupied. See [Stack.lean](Robust/Stack.lean).
2. A search program is a pair of natural numbers. Each number encodes a verifier and a fixed clock exponent. In round $t$, starting at zero, both verifiers have access to the input paired with a string of $t$ zeros. The first accepting round decides the answer. The positive verifier has priority within a round. If neither ever accepts, the program diverges. See [Restart.lean](Robust/Restart.lean) and [Oracle.lean](Robust/Oracle.lean).

The outer clock counts instructions in the first case and rounds in the second. On expiry a clocked program defaults to false. An unclocked decider must halt on every input. Lean proves monotonicity of completed runs and the direct inclusions `VM.raw_poly` and `VM.raw_turing`.

## From ordinary machines to these programs

Use two stacks per work tape, one for the cells left of the head in reverse order and one beginning at the head. Treat absence of a cell as blank. A head movement transfers a symbol between the stacks. A fixed alphabet needs only constant-size binary blocks. Finite control compiles to branches and jumps. To query the oracle, copy the query word in the required order to a spare binary stack, query, and restore the tapes according to the query convention. This takes linear time in the tape segment used. In $T$ steps the segment has length at most the input length plus $O(T+1)$, so the overhead is polynomial. A halting decider remains a halting decider. A polynomial time bound is dominated by $(n+2)^k$ for a sufficiently large fixed $k$.

## Why the numbered verifier takes polynomial time

A verifier index is a pair $(e,k)$. On a word of length $n$ it interprets instruction $e$ with allowance $b=(n+2)^k-1$. Every subprogram is also a natural number. Tuples are decoded by diagonal unpairing. All variable counters, indices and allowances are charged in unary. A fixed program may have a very large constant index.

[Tree.lean](Robust/Tree.lean) gives the semantics by finite oracle decision trees. Implement a tree by following the requested branch. **Materialising the whole tree could take exponential time.** For a bind, execute the first computation, then pass its returned value to the continuation. For substitution, invoke the replacement computation whenever the simulated machine asks a question. For replay, supply the given reply bits in order, stopping at the first unsupplied question or the final answer. These three procedures respect the recursive equations for `bind`, `subst` and `front`. Each continuation resumes a suspended computation. No prefix has to be regenerated when returning from a subroutine. When replay itself is an instruction it starts a fresh bounded call.

For $b>0$ put $r=\operatorname{share}(b)$, the largest nonnegative integer satisfying

$$
(r+4)r+r+1\le b.
$$

An allowance of zero gives a default answer. Otherwise the evaluator checks that the instruction number and input mass are at most $r$. Mass counts tags as well as data, including empty components. Each direct child receives at most $r$ units. A variable exponent is evaluated by multiplying with saturation after every step. A nested interpreter is started only if its clock fits. In particular arbitrarily deep simulated self-reference cannot bypass the budget.

To count recursive calls along a path, inspect [the instruction cases](Robust/Machine.lean).

| Operation | Maximum direct child evaluations |
| --- | ---: |
| Literal, elementary operation, identity, direct oracle query | 0 |
| Pair, composition or case analysis | 2 |
| Bounded stack simulation with a computed oracle | $r$ |
| Replay of a numbered verifier | 1 |
| Bounded trial of a verifier with a computed oracle | $1+r$ |
| Loop with computed fuel, initial state, step and exit | $r+3$ |

For the trial, the inner computation is one child. Each query invokes a further child, at most $r$ of them by the tree bound. The restriction on the loop counts its steps even for an ill-typed program. If $C(b)$ bounds the number of calls including the root, the inductive estimate is

$$
1+(r+3)(4r+1)\le 4b+1.
$$

[Calls.lean](Robust/Calls.lean) proves that estimate for every call tree satisfying the stated branching and allowance rules. The table is the paper argument applying those rules to a path-following implementation. [EngineBound.lean](Robust/EngineBound.lean) proves that on **every** path through the actual decision tree, query count and length are at most $b$. [Resources.lean](Robust/Resources.lean) bounds the mass at every leaf by $4b+2$, even on histories which give different replies to the same question.

Local work per call is polynomial in the original input, index and allowance. Decoding a unary index takes polynomial time by [Number.lean](Robust/Number.lean). In [Value.lean](Robust/Value.lean) the only enumeration of binary words stops at complete layers totalling at most the unary input bound. A saturating product never needs an intermediate larger than the cap times the base. The stack simulator uses at most one more stack than its index, with each stack bounded by input length plus ticks, as proved in [Bounds.lean](Robust/Bounds.lean). A scan of the entire represented stack array per tick suffices. All continuations can be stored on an ordinary work tape. Even scanning the entire stack of pending calls for each operation costs polynomial time by the preceding bounds.

Thus a fixed numbered verifier runs in polynomial time on an ordinary oracle machine. In a search program run for $T$ rounds the paired inputs have length $O(n+T+1)$. There are at most $2T$ verifier runs, with the same two fixed exponents throughout. A polynomial outer clock therefore gives polynomial time. Without that clock the implementation is still an ordinary oracle computation. Raw programs can be run directly on tapes with polynomial overhead as well.

## What Lean proves about the numbering

The second question is whether **enough** programs occur in the enumeration to justify diagonalising against it. This is proved in Lean. The construction of a selector, its parallel use and the four-colour partition are all programs in [the typed language](Robust/Programs.lean). Its loop explicitly limits growth of state. For each derivation, `VM.compile` supplies a program number and a polynomial threshold above which the output is correct. A larger allowance may change the behaviour of arbitrary ill-formed code. The theorem requires stability only of the generated programs.

The proof joins the index and a sufficiently large fixed exponent. `VM.complete` gives the required number and `VM.adequate` also proves soundness and eventual success of the bounded tester. Finally `VM.poly_iff` and `VM.turing_iff` connect the two program predicates to the relations used in the degree argument. None of these theorems assumes the [alternative compiler into raw stacks](Compilation.md).
