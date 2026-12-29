# Arithmetic conservation for New Foundations

[Embedding.lean](Embedding.lean) proves `NFTransfer.elementary_embedding`.

For every nonempty model $M$ of NFU with Infinity, there is a pure NF model $N$ with Infinity and an elementary embedding
$e : A(M) \to A(N)$ of their **Frege arithmetic** in the language $0,S,+,\times$.
The same model satisfies all three conditions below.

- $T^N(e(a)) = e(a)$ for every $a$.
- Some $b$ exceeds every $e(a)$ and satisfies $T^N(b)<b$.
- Some $c$ exceeds every $e(a)$ and satisfies $c<T^N(c)$.

In particular, $N$ fails the Axiom of Counting. The source need not satisfy counting or its negation.
The elementary embedding preserves truth in both directions for every arithmetic formula under every
assignment of its variables. The arithmetic language omits $T$. The theorem makes no initial-segment claim.

The target carries the existing `NFUCut.Model` structure with every object a set.
It also satisfies `ConNF.NF.IsNF`, including full stratified comprehension.
The model domains live in Lean's `Type`. There is no countability or standardness assumption.

The corollary `NFTransfer.arithmetic_conservation` proves that the same arithmetic formulas
are valid under all assignments in NFU with Infinity and in the subclass of pure NF models with
Infinity and failure of counting. This is a semantic corollary. The file does not formalize a
completeness theorem for a deductive calculus.

[CoMotion.lean](CoMotion.lean) strengthens the result in `NFTransfer.cofinal_elementary_embedding`.
In the same target, the fixed points of $T$, the points moved up, and the points moved down
are each cofinal in $A(N)$. Thus one can find examples of all three kinds above any specified
target number, while the embedded copy is itself bounded.

## Proof

The construction uses the finite towers in [the existing interpretation](../nf-bb192/interpretations).
It implements the shift directly by an ultrafilter construction.

1. [Source.lean](Source.lean) supplies a tower of each standard height, with its host arithmetic
   identified with $A(M)$. [Count.lean](Count.lean) and [Frege.lean](Frege.lean) count inside the host.
   A numeral of size $k$ at a chosen level collects the objects one level below whose extensions
   two levels below have size $k$. This works for nonstandard $k$ too.
2. [Shift.lean](Shift.lean) and [Sections.lean](Sections.lean) use placements $s:\mathbb Z\to\mathbb N$.
   A section can inspect finitely many coordinates of the placement. The ultrafilter makes each
   prescribed finite list of coordinates increasing in index order and preserves the truth of each
   finite-coordinate test under shift. Restricting the tests matters. No individual placement
   is required to increase on the whole of $\mathbb Z$.
3. [Collapse.lean](Collapse.lean) verifies the finite Hailperin axioms after the collapse.
   [Bridge.lean](Bridge.lean) carries the resulting NF model into the existing NFU arithmetic development.
4. [Codes.lean](Codes.lean), [Successor.lean](Successor.lean) and [Numerals.lean](Numerals.lean)
   identify the natural numbers of the collapse with local number sections modulo almost-everywhere
   equality. Host induction puts every code into every inductive set. The target's induction then
   shows every natural belongs to the set of codes. [AddMul.lean](AddMul.lean) transfers the
   recursion equations via the target's arithmetic graphs.
5. [ArithLos.lean](ArithLos.lean) proves Łoś's theorem for this restricted collection of sections.
   The constant sections give the elementary embedding. [TTransfer.lean](TTransfer.lean) proves
   that the actual singleton-image operation $T^N$ acts on representatives by the backward shift.

The two witnesses are explicit in [Moving.lean](Moving.lean).
Write $d$ for the height index and $r$ for an independently cofinal source number.
Use the local sections

$$b=r+s(0),\qquad c=r+(d-s(0)).$$

Almost everywhere $s(-1)<s(0)<d$. Applying $T$ replaces $s(0)$ by $s(-1)$, decreasing $b$
and increasing $c$. Cofinality of $r$ puts both above every constant section, even for
nonstandard source arithmetic.

For the cofinality strengthening, fix any section and the finite list of placement coordinates
it uses. For each tower index, bound its values over all assignments of these coordinates below
the height index. There are only finitely many such assignments. The bound is independent of
the placement, so it represents a fixed point. Every given placement eventually lies inside
these finite boxes. Taking the successor gives a strictly larger fixed point. Adding either
of the two moving witnesses to it gives a still larger number moving in the chosen direction.

## Build

From this directory in a checkout of `wlad-svennik/notes`, with Python 3.8 or later and elan installed, run

```sh
python3 prepare.py
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Embedding.lean
lake env lean CoMotion.lean
```

The toolchain is Lean 4.35.0-rc2. The Lake manifest pins mathlib and its dependencies.
A single build thread reduces peak memory for the large host construction.

`prepare.py` checks the Git blob IDs of twelve files from
[the pinned interpretation](https://github.com/wlad-svennik/notes/tree/548fd1faa4c681a4e217eb99a00816a803396f99/nf-bb192/interpretations)
and stages them under `base/`. It reads the neighbouring files first and falls back to the pinned Git
commit if a file has changed. The only source adjustments are the module paths on disk and the import
headers of `Host`, `NFUCut` and `NFModel`, which use [Minimal.lean](Minimal.lean).
The original statements and proofs are unchanged.

The last two commands print the axiom dependencies of all three results. Each should list only
`propext`, `Classical.choice` and `Quot.sound`.
