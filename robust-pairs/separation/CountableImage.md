# Countable images from elementary to polynomial time

**R. Gutin** · Lean 4.19.0 · 29 December 2026

Let $h$ take the elementary-time Turing degrees of all binary languages to the polynomial-time Turing degrees. Suppose it preserves binary joins and has a Borel lift $F$ on Cantor space, so $[F(X)]_{\mathrm P}=h([X]_{\mathrm E})$.

**The image has a greatest element.** More precisely, some degree $a$ satisfies

$$
\forall b\; h(b)\le h(a),\qquad
\forall b\ge a\; h(b)=h(a).
$$

Every degree below $h(a)$ is represented by one of countably many programs relative to a fixed representative of $h(a)$. Hence the image is countable. The enumeration need not be effective. No assumption on the sizes of the fibres is needed.

[Robust.Classic.countableImage](Separation/ClassicImage.lean) states this directly for the two quotient orders defined by halting multitape oracle machines. [Sep.Image.countableImage](Separation/CountableImage.lean) uses the equivalent indexing of binary words by natural numbers.

Here the existence of a Borel lift is a hypothesis. For an arbitrary order isomorphism the [separate lifting argument](README.md) supplies one. A countable image then precludes an isomorphism, since the polynomial degrees are uncountable.

## Where the stronger conclusion comes from

Suppose $F$ equals a fixed language $C$ on a comeager subset of a cylinder. Given any $Y$, zero out the prefix fixed by that cylinder to obtain $T$. Translation by bitwise XOR with $T$ preserves the cylinder. Choose $Z$ so that both $Z$ and $Z+T$ belong to the subset. Their tagged union computes $Y$ by XOR and a finite correction. Then

$$
F(Y)\le_{\mathrm P} F(Z)\oplus F(Z+T)=C\oplus C\equiv_{\mathrm P} C.
$$

This is [greatest_of_generic](Separation/ImageFibre.lean). If no greatest output degree exists, every cylinder therefore has two refinements on which one output bit generically takes opposite values. [The counting argument](Separation/ImageBound.lean) rules this out. Put $L(n)=2^{2^{2^n}}$. After $n$ steps the simulations need only the first $L(K+Cn)$ bits of $F(X)$, with fixed $K,C$. By varying a second oracle, the elementary selector can request any of $L(2^n)$ independent bits of $X$. For large $n$ two blocks must have the same short message, yet some request distinguishes them.

[genericImage](Separation/CountableImage.lean) also shows that the greatest degree occurs for comeagerly many inputs. The lift can still vary within that degree. [The sharpness example](Separation/ImageSharp.lean) maps each input to the first level of an increasing chain that bounds it, using a second chain for the outputs and a common upper bound when there is no such level. The map preserves zero and its image is countably infinite.

The shift argument builds on the work of Bjørn Kjos-Hanssen cited in the [non-isomorphism proof](README.md). The proof and formalisation were developed with AI assistance.

## Check the proof

Run `./verify-image.sh` in this directory with the adjacent `../lean` project present. [ImageAudit.lean](ImageAudit.lean) checks the quantifiers and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
