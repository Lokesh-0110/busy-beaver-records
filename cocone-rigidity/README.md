# Turing cocones and elementary-time degrees

R. Gutin · 29 December 2026 · Research draft developed with AI assistance

## What is proved

**Every isomorphism between principal upper cones of the elementary-time Turing degrees fixes every degree in its domain.** Write $C_a=\{x:a\le x\}$. If $e:C_a\cong C_b$, then $e(x)=x$ in the ambient degree order for every $x\in C_a$. In particular, $C_a\cong C_b$ exactly when $a=b$, and each cone is rigid.

~~~lean
theorem iso_apply_val {a b : StackDegree}
    (e : Set.Ici a ≃o Set.Ici b) (x : Set.Ici a) :
    (e x).val = x.val
~~~

[Elementary.StackCone.iso_apply_val](lean/Elementary/UpperCones.lean) compares the two underlying degrees directly. The proof assumes neither equality of the bases nor an extension of the isomorphism to the whole order. The [audit](lean/AuditElementary.lean) expands the two domains and restates the degree order using the paper’s exact clock on finite binary words. [Elementary.stack_rigidity](lean/Elementary/MachineDegrees.lean) gives rigidity of the full order.

Let $D_S$ be the order of Turing degrees outside the upper cones based at members of $S$. For countable $S,T$, **every order isomorphism from $D_S$ to $D_T$ fixes each surviving Turing degree**. Thus such an isomorphism exists exactly when the two unions of deleted cones coincide. For singleton families the two bases must be equal.

This answers [Noah Schweber's 2018 question](https://mathoverflow.net/questions/306570/co-cones-in-the-turing-degrees) affirmatively. The base itself is deleted. The isomorphism is given only as an order isomorphism. In particular there is no assumed global extension, regularity or preservation of operations on deleted outputs.

The accompanying paper is [available as a PDF](RigidityAndCocones-Revised.pdf) and [as LaTeX](RigidityAndCocones-Revised.tex). Pages 13–14 give the countable result, its application to the Muchnik lattice and the scope of the formalisation. Lean verifies the elementary-time assertions in Theorem 2. The elementary-time cocone result, the extension to other growth functions and the comparison of different clocks remain paper arguments.

## Rebuilding with Lean

The source package pins Lean 4.35.0-rc2 and Mathlib at commit 065356127b1dc0016f66b7283ce0ce2c4055aa55. It contains all the required non-Mathlib research modules. You need a Lean installation with the indicated toolchain, Lake, Git and access to the Mathlib dependencies on first use. A complete Mathlib cache download may be large.

~~~sh
cd lean
lake exe cache get
lake build Cocones
lake env lean Audit.lean
~~~

For the elementary-time rigidity and upper-cone theorems, also run the following from the same directory.

~~~sh
lake build Elementary
lake env lean AuditElementary.lean
~~~

Alternatively, after obtaining the dependencies and their cache, run the clean verifier. It compiles the local dependency graph in topological order into a fresh .verify directory and checks the axiom reports. It uses only the Python standard library and Lean. Omit the flag to check just the ordinary Turing and Muchnik results. Set JOBS=1 for serial compilation.

~~~sh
lake env python3 verify.py --elementary
~~~

The included [verification log](verification.txt) records the clean verifier run, including the axiom reports. For this run Lake used local copies of Mathlib and its dependencies at the pinned revisions. No compiled research modules are shipped. The direct verifier and a further kernel replay with `leanchecker` both passed. A fresh network download of the full Mathlib cache was not tested here.

To repeat the replay with the Lean distribution’s kernel checker, run this from the lean directory after the clean verifier with both targets enabled. The log lists every checked research module. To limit peak memory, the replay uses batches of at most 15 modules.

~~~sh
export LEAN_PATH="$PWD/.verify"
export LEAN_NUM_THREADS=1
awk '/^Checking /{print $2}' ../verification.txt | xargs -n 15 lake env leanchecker
~~~

## Reading the ordinary proof

Start with [Audit.lean](lean/Audit.lean). It expands the cocone and countable deletion statements without the project abbreviations. It also restates the Muchnik interval result using ordinary Turing reducibility on oracles. The Turing degree type is the quotient by mutual Mathlib Turing reducibility of binary characteristic functions. The following declaration names are in the Cocones namespace.

| Declaration | Conclusion |
| --- | --- |
| [schweber](lean/Cocones/Main.lean) | Two nonzero bases with nonisomorphic cocones exist. |
| [cocones_orderIso_iff](lean/Cocones/Main.lean) | Cocones are isomorphic exactly when their bases agree. |
| [iso_apply_val](lean/Cocones/Main.lean) | Every isomorphism fixes the underlying degree of every input. |
| [survivors_orderIso_iff_coinitial](lean/Cocones/Main.lean) | Each base in either countable family lies above a base in the other. |
| [survivors_iso_apply_val](lean/Cocones/Main.lean) | Pointwise fixation holds for these countable deletions as well. |
| [Muchnik.countableIntervals_orderIso_iff](lean/Cocones/MassProblems.lean) | For countable mass problems, intervals below their degrees are isomorphic exactly when the problems are Muchnik equivalent. |
| [Muchnik.countable_iso_apply_val](lean/Cocones/MassProblems.lean) | Every degree in these intervals is fixed. Internal problems may be uncountable. |
| [Muchnik.full_rigidity](lean/Cocones/MassProblems.lean) | Taking the empty mass problem as top recovers rigidity of the whole Muchnik order. |

The proof has three steps.

1. [Base](lean/Cocones/Base.lean) transports an ambient join only when its value survives. [Mask](lean/Cocones/Mask.lean) makes independent columns and gives countably many Borel guesses on generic inputs.
2. [Lists](lean/Cocones/Lists.lean), [Translated](lean/Cocones/Translated.lean) and [Compare](lean/Cocones/Compare.lean) compare rows. [Selection](lean/Cocones/Selection.lean) extracts a Borel lift valid at **each** surviving input. In the formal proof the list operation is 2-adic addition and the labels have the discrete topology.
3. [RecoverGeneric](lean/Cocones/RecoverGeneric.lean) weakens the addition hypothesis of the real-variable decoder to generic pairs. [Recovery](lean/Cocones/Recovery.lean) bounds the four auxiliary values by one surviving join and shows target membership before applying the inverse. [Main](lean/Cocones/Main.lean) applies the argument in both directions. This replaces the alternative shift argument on page 12.

[Muchnik](lean/Cocones/Muchnik.lean) interprets the surviving degrees using a first-order formula in the interval. [MassProblems](lean/Cocones/MassProblems.lean) verifies the connection to the quotient by mutual weak reducibility.

## Reading the elementary-time proof

### What the order measures

[Stacks](lean/Elementary/Stacks.lean) defines a deterministic finite control with three binary stacks. The first initially holds the input word. The other two start empty. The machine sees the top symbols, including a distinct empty symbol, and the answer to the word on the query stack. A transition can push or pop at most one bit per stack. Writing a query of length $m$ from an empty stack takes at least $m$ transitions. Words are indexed from zero in length-lexicographic order. The two inverse laws for this indexing are checked.

For languages $A,B$, the theorem [stackDeg_le_iff](lean/Elementary/MachineDegrees.lean) identifies $[A] \le [B]$ with the existence of a machine and fixed natural numbers $k,K$, with $K>0$, which on every input of length $n$ answers $A$ using oracle $B$ in at most

$$
K\big(g^{\circ k}(n)+1\big) \qquad\text{steps}, \qquad g(n)=2^{(n+2)^2}.
$$

The machine may diverge on other oracles. [IterateClock](lean/Elementary/IterateClock.lean) proves that the displayed bounds, pure iterates of $g$, and the arithmetic clock expressions give the same criterion even for a fixed machine. [MachineDegrees](lean/Elementary/MachineDegrees.lean) takes the quotient by mutual reducibility.

### Two simulations

Working inside the proof is easier with [elementary programs](lean/Elementary/Program.lean). These have arithmetic, oracle queries, bounded sums, oracle substitution and iteration with an explicit value bound. [Resource](lean/Elementary/Resource.lean) bounds their values, evaluation costs and oracle positions uniformly. The two simulations justify this choice independently of any unit-cost arithmetic convention.

- [StackCompiler](lean/Elementary/StackCompiler.lean) encodes the three stacks and finite control by a natural number. A bound on the configuration code makes bounded iteration exact through the timeout. Halting states are absorbing.
- [StackReverse](lean/Elementary/StackReverse.lean) implements each program by a single machine and a single elementary clock for all oracles. [StackIO](lean/Elementary/StackIO.lean) handles the binary words. [StackArith](lean/Elementary/StackArith.lean) implements arithmetic by stack operations. [StackOracle](lean/Elementary/StackOracle.lean) handles substituted oracles inside nested loops. [StackClose](lean/Elementary/StackClose.lean) converts the bound on the word index to a bound on its length.

Thus `stackRed_iff` gives the same reduction on each pair of languages, and `machineIso` identifies their two quotient orders on the same representatives.

### From an automorphism to a reduction

1. [LiftBase](lean/Elementary/LiftBase.lean), [LiftLists](lean/Elementary/LiftLists.lean) and [Lift](lean/Elementary/Lift.lean) obtain a Borel lift on all inputs. Comparing countable lists on a common open rectangle selects the correct candidate at each oracle.
2. [Labels](lean/Elementary/Labels.lean) and [FairLabels](lean/Elementary/FairLabels.lean) produce visible witnesses. [Arrays](lean/Elementary/Arrays.lean) and [Prefix](lean/Elementary/Prefix.lean) implement the four-input interpolation and prefix coding. [RealizeOps](lean/Elementary/RealizeOps.lean) uses preservation of joins to supply the local equations. At this point the program indices may vary with the tuple.
3. [Uniform](lean/Elementary/Uniform.lean) and [Conclusion](lean/Elementary/Conclusion.lean) select fixed programs and prove eventual correctness of the finite search. [RealizeBound](lean/Elementary/RealizeBound.lean) uses the three programs’ query bounds to compute a sufficient table width. [FiniteSearch](lean/Elementary/FiniteSearch.lean) implements the search and incorporates the finitely many early answers. This step needs an effective bound beyond the compactness argument in [Main](lean/Elementary/Main.lean).
4. [RealizeRecovery](lean/Elementary/RealizeRecovery.lean) pulls the inequality back through the isomorphism and removes the generic parameters. [Cancellation](lean/Elementary/Cancellation.lean) removes the random parameter via a strict majority on a cylinder, implemented in [Majority](lean/Elementary/Majority.lean). [Rigidity](lean/Elementary/Rigidity.lean) supplies all four reduction lemmas and applies the argument in both directions. The order isomorphism between the two models then gives `stack_rigidity`.

### What changes above a base

An arbitrary input degree $x$ may lie outside the domain of $e$. [ConeBase](lean/Elementary/ConeBase.lean) defines $P(x)=e(a\vee x)$ and $Q(y)=e^{-1}(b\vee y)$. Their composites satisfy

$$
Q(P(x))=a\vee x, \qquad P(Q(y))=b\vee y.
$$

For example, if $x$ is the least degree, the first composite returns $a$. Treating it as the identity on all inputs would lose the base. Three steps account for those extra joins.

1. [ConeCover](lean/Elementary/ConeCover.lean) constructs columns independent even with access to the target base. [ConeLists](lean/Elementary/ConeLists.lean) and [ConeLift](lean/Elementary/ConeLift.lean) use generic meets after adjoining the source base. They produce Borel representatives for $P$ and $Q$ on all inputs.
2. Each binary test already has an input of degree $P(x)\ge b$. Hence $P(x\vee Q(y))=P(x)\vee b\vee y=P(x)\vee y$. [ConeOps](lean/Elementary/ConeOps.lean) uses this identity to run the same finite decoder.
3. For $a\le x$, the packed input used by the decoder already computes $a$. [ConeRecovery](lean/Elementary/ConeRecovery.lean) therefore removes the auxiliary oracles and proves $x\le e(x)$. Applying this inequality to the inverse at $e(x)$ gives $e(x)\le x$. [UpperCones](lean/Elementary/UpperCones.lean) transfers equality to the machine-defined degrees.

The other declarations in `Elementary.StackCone` include `bases_eq`, `orderIso_iff`, `rigidity` and `orderIso_iff_mutual`. The last one characterises isomorphism of cones based at two languages by their mutual elementary-time Turing reducibility.

## Credits and licence

The Lean code is distributed under [Apache 2.0](lean/LICENSE). See [NOTICE](lean/NOTICE) and the [upstream porting notes](lean/OAI/PORTING.md). The proof substantially reuses [OpenAI's DegreeRigidity](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Computability/DegreeRigidity) through [Bjørn Kjos-Hanssen's truth-table and Turing cone project](https://github.com/bjoernkjoshanssen/tt-auto/tree/968b04527849fc6e2e3b055f53733b6c06ae7fdb). The selected modules are in lean/OAI and lean/RequestProject. Two full Mathlib imports have been narrowed as recorded in NOTICE. Adapted files under lean/Cocones and lean/Elementary retain source notices.

The accompanying paper credits Kjos-Hanssen's [arithmetical](https://github.com/bjoernkjoshanssen/arithmetical-degrees/tree/168466aa4dbbffc167620188b51259e111555c45), [bounded truth-table](https://github.com/bjoernkjoshanssen/btt-degrees/tree/974010454e8f4a9ff4919d8acd80add4972b1b1a) and [binary linear](https://github.com/bjoernkjoshanssen/linear-degrees/tree/b51f16d8f364d36482dbdd4483cf4ff0c12c7a3d) projects for simultaneous equations, finite differences and generic candidates respectively. These three are mathematical precedents. Their code is not required to build this package.

The upstream cone work credits ChatGPT 6 Pro under Bjørn Kjos-Hanssen's mathematical direction. Earlier upstream work retains this acknowledgement: “This project was edited by [Aristotle](https://aristotle.harmonic.fun).” The suggested inherited co-author line for that earlier work is preserved below.

> Co-authored-by: Aristotle (Harmonic) &lt;aristotle-harmonic@harmonic.fun&gt;

Kernel verification does not establish historical priority. This draft makes no claim of endorsement by the developers of the upstream projects.
