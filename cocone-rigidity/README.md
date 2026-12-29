# Turing cocones and elementary-time degrees

R. Gutin · 29 December 2026 · Research draft developed with AI assistance

## What is proved

Let \(D_S\) be the order of Turing degrees outside the upper cones based at members of \(S\). For countable \(S,T\), **every order isomorphism from \(D_S\) to \(D_T\) fixes each surviving Turing degree**. Thus such an isomorphism exists exactly when the two unions of deleted cones coincide. For singleton families the two bases must be equal.

This answers [Noah Schweber's 2018 question](https://mathoverflow.net/questions/306570/co-cones-in-the-turing-degrees) affirmatively. The base itself is deleted. The isomorphism is given only as an order isomorphism. In particular there is no assumed global extension, regularity or preservation of operations on deleted outputs.

The accompanying paper is [available as a PDF](RigidityAndCocones-Revised.pdf) and [as LaTeX](RigidityAndCocones-Revised.tex). Pages 13–14 give the countable result, its application to the Muchnik lattice and the scope of the formalisation. The elementary-time theorem is still a paper argument. The two Lean targets have different scopes.

## Rebuilding with Lean

The source package pins Lean 4.35.0-rc2 and Mathlib at commit 065356127b1dc0016f66b7283ce0ce2c4055aa55. It contains all the required non-Mathlib research modules. You need a Lean installation with the indicated toolchain, Lake, Git and access to the Mathlib dependencies on first use. A complete Mathlib cache download may be large.

~~~sh
cd lean
lake exe cache get
lake build Cocones
lake env lean Audit.lean
~~~

For the elementary-time lemmas, also run the following from the same directory.

~~~sh
lake build Elementary
lake env lean AuditElementary.lean
~~~

Alternatively, after obtaining the dependencies and their cache, run the clean verifier. It compiles the local dependency graph in topological order into a fresh .verify directory and checks the axiom reports. It uses only the Python standard library and Lean. Omit the flag to check just the ordinary Turing and Muchnik results. Set JOBS=1 for serial compilation.

~~~sh
lake env python3 verify.py --elementary
~~~

The included [verification log](verification.txt) records the clean verifier run, including the axiom reports. For this run Lake used local copies of Mathlib and its dependencies at the pinned revisions. No compiled research modules are shipped. The release was checked using the direct clean verifier. A fresh network download of the full Mathlib cache was not tested here.

For an optional further replay with the Lean distribution's kernel checker, run this from the lean directory after the clean verifier with both targets enabled. It names every checked research module, using the file list recorded in the log.

~~~sh
export LEAN_PATH="$PWD/.verify"
lake env leanchecker $(awk '/^Checking /{print $2}' ../verification.txt)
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

## Elementary-time work and its boundary

The main conditional theorem is [Elementary.Decoder.decode_from_countable](lean/Elementary/Conclusion.lean). It starts with measurable maps, relative continuity and countable fibres of the inverse on a comeager set. It assumes a countable family of continuous operators making the specified local equations available at generic points. It selects two fixed indices, a common cylinder and a nonempty open set for the auxiliary inputs. For almost every fair-coin labelling the resulting finite search is correct on all sufficiently large bits for generic auxiliary inputs in that open set, given a sufficient query range.

- [Labels](lean/Elementary/Labels.lean) and [FairLabels](lean/Elementary/FairLabels.lean) prove the visible-witness lemma, including the actual product measure and the sharper bound j < c + 2i + 3.
- [Cube](lean/Elementary/Cube.lean), [Interpolation](lean/Elementary/Interpolation.lean), [Transport](lean/Elementary/Transport.lean) and [Switch](lean/Elementary/Switch.lean) formalise the sixteen-corner identity, truncation, box-preserving changes of variables and the fixed composition of target operators.
- [Bridge](lean/Elementary/Bridge.lean) and [Uniform](lean/Elementary/Uniform.lean) build the three tests and select operators from the countable family.
- [Decode](lean/Elementary/Decode.lean) and [Search](lean/Elementary/Search.lean) prove simultaneous correctness, soundness at exceptional tuples and completeness. The Boolean search quantifies over a finite set of tables. [Main](lean/Elementary/Main.lean) separately proves existence of a finite query range by compactness.
- [Costs](lean/Elementary/Costs.lean) bounds work over the same search space by a fixed double exponential in the call bound under a polynomial per-candidate charge. The audit is [AuditElementary.lean](lean/AuditElementary.lean).

The missing steps include defining the clocked machine model, deriving the Borel lifts and availability of those local operators from an isomorphism of its degrees, proving effective use and runtime bounds for the implementations, and removing the extra oracles in that model. Continuity alone gives no elementary bound. No checked theorem in this package asserts full rigidity of the elementary-time degrees or the comparison between different clocks.

## Credits and licence

The Lean code is distributed under [Apache 2.0](lean/LICENSE). See [NOTICE](lean/NOTICE) and the [upstream porting notes](lean/OAI/PORTING.md). The proof substantially reuses [OpenAI's DegreeRigidity](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Computability/DegreeRigidity) through [Bjørn Kjos-Hanssen's truth-table and Turing cone project](https://github.com/bjoernkjoshanssen/tt-auto/tree/968b04527849fc6e2e3b055f53733b6c06ae7fdb). The selected modules are in lean/OAI and lean/RequestProject. Two full Mathlib imports have been narrowed as recorded in NOTICE. Related files under lean/Cocones contain their own adaptation notices.

The accompanying paper credits Kjos-Hanssen's [arithmetical](https://github.com/bjoernkjoshanssen/arithmetical-degrees/tree/168466aa4dbbffc167620188b51259e111555c45), [bounded truth-table](https://github.com/bjoernkjoshanssen/btt-degrees/tree/974010454e8f4a9ff4919d8acd80add4972b1b1a) and [binary linear](https://github.com/bjoernkjoshanssen/linear-degrees/tree/b51f16d8f364d36482dbdd4483cf4ff0c12c7a3d) projects for simultaneous equations, finite differences and generic candidates respectively. These three are mathematical precedents. Their code is not required to build this package.

The upstream cone work credits ChatGPT 6 Pro under Bjørn Kjos-Hanssen's mathematical direction. Earlier upstream work retains this acknowledgement: “This project was edited by [Aristotle](https://aristotle.harmonic.fun).” The suggested inherited co-author line for that earlier work is preserved below.

> Co-authored-by: Aristotle (Harmonic) &lt;aristotle-harmonic@harmonic.fun&gt;

Kernel verification does not establish historical priority. This draft makes no claim of endorsement by the developers of the upstream projects.
