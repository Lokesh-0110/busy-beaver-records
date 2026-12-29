# Elementary time and the strongly Cantorian cut

[Essay](README.md) · [The independent degree-theoretic argument](Degrees.md)

Throughout this note assume that Quine's NF has a model. Work in ordinary classical model theory. We make a statement about standard Turing machines and their interpretations in *all* models. We use Frege natural numbers. A binary word is coded by prefixing a leading $1$ to its bits. Use the usual arithmetisation of deterministic runs.

## The time criterion

Let $E_0(n)=n+2$ and $E_{h+1}(n)=2^{E_h(n)}$. Write ELEMENTARY for the union of deterministic time classes bounded by these functions, with **standard** $h$. Starting with a polynomial instead makes no difference to the union.

For a model $M$ of NF, set

$$
T(|A|)=|\{\{a\}:a\in A\}|,\qquad
I_M=\{n\in\mathbb N^M:(\forall j\le n)\ T(j)=j\}.
$$

An SC length is a length in $I_M$. The cut can be external. AxCount says $T$ fixes all the natural numbers.

**Theorem.** A language $L$ is in ELEMENTARY if and only if there is an ordinary deterministic decider $P$ for $L$ with the following property. For every $M\models\mathrm{NF}+\neg\mathrm{AxCount}$ and every internal binary word $w$ of SC length, the first halting time of $P$ on $w$, computed in $M$, exists and is SC.

The machine is fixed before the model is chosen. It must decide $L$ on standard words. No external language has to be assigned values at nonstandard words. The forward implication allows a change of implementation. The reverse implication gives an elementary bound on the standard running time of the very decider in the hypothesis.

## Why fixed heights work

The arithmetic of NF satisfies PA. The formulas defining its domain and arithmetic relations admit stratifications in which all free numerical arguments have the same type. The graph formula $T(a)=b$ puts $b$ one type above $a$. The operation $T$ acts as an automorphism of arithmetic. These facts are recalled in the references below.

For completeness, a finite set $A$ of cardinality $n$ has a set-coded singleton map exactly when $n\in I_M$. Restricting this map to subsets gives one direction. Conversely, the interval $[0,n)$ has cardinality $T^2(n)=n$ when $n\in I_M$. The stratified relation

$$
\{\langle T(j),\{j\}\rangle:j<n\}
$$

is precisely the singleton map on this interval. Transport it to $A$ using a bijection and the induced bijection of singleton images. Here one may use definable type-level Quine pairs.

If $b\in I_M$, then $T$ fixes $2^b$. For every $u<2^b$ and every $j<b$, the $j$th bits of $u$ and $T(u)$ agree because the bit relation is arithmetic and $T(j)=j$. Binary uniqueness in the model gives $T(u)=u$. Thus $2^b\in I_M$. The cut is also closed under successor, addition and multiplication, for instance by bounding sums and products by two successive exponentials of the larger argument plus a constant. Hence $E_h$ preserves the cut for every standard $h$.

Given an elementary-time decider, choose $h$ large enough for $E_h$ to bound its standard running time on every input length. Use an explicit clock that forces termination after that many simulated steps, returning a default bit if needed. One can build the clock in unary by iterated doubling for a fixed number of levels. PA verifies the resulting elementary bound, including simulation overhead, by ordinary induction on the loops. The clock never changes a standard answer. In every model the new machine therefore halts in the cut on every input whose length belongs to it.

## Getting a countermodel from fast growth

The converse uses the following lemma. Its proof explains the occurrence of a *fixed* tower height.

**Lemma.** Suppose an arithmetic relation $F(d,t)$ has standard witnesses exceeding every fixed tower bound, in the following sense. For each standard $h$ there are arbitrarily large standard $d$ and standard $t>E_h(d)$ with $F(d,t)$ true in the arithmetic of every NF model. Then some model of $\mathrm{NF}+\neg\mathrm{AxCount}$ has

$$
F(d,t),\qquad d\in I_M,\qquad t\notin I_M .
$$

We take $F$ to have no parameters other than standard numerals. Additional witnesses, such as an input word, can be quantified in $F$.

**Proof.** The plan is to hold the interval through $d$ pointwise fixed while making two positions below $t$ interchangeable. A change of membership will convert this freedom into failure of strong Cantorianity.

### 1. Count the finite tests

Fix a model of NF and for the moment a standard $d$. Hold $C=[0,d]$ fixed. Two $r$-tuples agree at level zero if the map sending one to the other and fixing $C$ preserves and reflects every equality and membership atom on the displayed elements. Call this relation $G_0^r$.

For $G_{k+1}^r$, require level-zero agreement and that any one-point extension on either side can be matched on the other side with $G_k^{r+1}$ agreement. All points of the membership universe are allowed. At each level this is an equivalence relation. The next classification records the atomic diagram and the set of previous-level classes of extensions.

In the pure membership language the number of classes is at most

$$
B_0(d,r)=2^{2(d+1+r)^2},\qquad
B_{k+1}(d,r)=B_0(d,r)\,2^{B_k(d,r+1)} .
$$

Indeed, the first bound counts truth assignments to the atoms, and the second counts sets of extension classes. For each fixed $k,r$ this is bounded by some $E_h(d)$. In particular if $t>B_k(d,1)$, two distinct numbers below $t$ agree for $k$ rounds over $C$.

### 2. Pass to a single automorphism

Expand the language by constants $d,t,u,v$ and relations $R_r$ on pairs of $r$-tuples for $r\ge1$. Require NF, $F(d,t)$, $d$ above every standard numeral, $T$ pointwise fixed through $d$, and distinct natural numbers $u,v<t$ with $R_1(u,v)$. For each $r$ require the following.

- A pair in $R_r$ agrees at level zero over $[0,d]$.
- Every one-point extension in either direction has a match in $R_{r+1}$.

The first requirement uses first-order quantification over $[0,d]$ to express agreement with its elements. Only equality and membership of the **original** language are tested. In particular, the new constant symbols $u,v$ are not pinned. These sentences are external model-theoretic hypotheses and need not be stratified comprehension instances.

Consider a finite fragment. Take $m$ at least the largest relation index mentioned and at least one. Choose large standard witnesses $d,t$ with $t>B_{m-1}(d,1)$. Standard numbers are fixed by $T$. Interpret $R_r$ for $1\le r\le m$ by $G_{m-r}^r$ and use the two numbers from the counting argument. This satisfies the fragment.

By compactness and downward Löwenheim–Skolem take a countable model of all the requirements. Starting with $u\mapsto v$, alternately include each element in the domain and in the range, using the extension axioms. Atomic agreement gives an automorphism $\sigma$ of the NF reduct fixing $[0,d]$ pointwise and sending $u$ to $v$.

### 3. Change the type shift

If $T(u)\ne u$, the model already works. Otherwise retain the same domain and define

$$
x\in' y\quad\Longleftrightarrow\quad x\in\sigma(y).
$$

Extensionality follows from the bijectivity of $\sigma$. For any stratified formula, truth in the new structure is truth in the old one after applying $\sigma^i$ to each free argument assigned relative type $i$. For a membership atom the two exponents differ by one, and the quantifier step uses bijectivity. Negative types use inverse powers. For comprehension assign the element variable type zero. Form the extension of the transformed formula in the old structure and take the object $\sigma^{-1}(S)$, where $S$ is that extension. This gives the required set in the new structure.

Arithmetic relations have all free arguments at relative type zero. Thus the arithmetic structure, including the truth of $F(d,t)$, is unchanged. The type difference in the graph of $T$ instead gives

$$
T'(a)=b\quad\Longleftrightarrow\quad T(a)=\sigma(b).
$$

Consequently $T'$ fixes every number through $d$, but $T'(u)=\sigma^{-1}(u)\ne u$. Since $u<t$, the new model falsifies counting and witnesses the lemma. $\square$

## Two applications

**Running time.** Suppose the decider in the theorem has no elementary standard time bound. Take $F(d,t)$ to say that some word of length $d$ has first halting time $t$ on this machine. For every fixed tower height there are arbitrarily large standard counterexamples, since a larger height absorbs finitely many exceptions. Each particular standard run is certified by a finite computation which PA can check. The lemma contradicts the stated SC time property. This completes the theorem.

The corresponding witness predicates are especially simple. Ask whether there exists an SC time at which the machine first stops with bit zero, and likewise for bit one. Each test only has to inspect a bounded computation. Determinism gives disjointness, and the all-model time condition makes the tests exhaustive on SC-length inputs. The particular choice of verifier matters here.

**A small description of a large number.** Apply the lemma to $t=H(d)$, where $H(0)=1$ and $H(d+1)=2^{H(d)}$. For any fixed $h$, eventually $H(d-h)>d+2$, so $H(d)>E_h(d)$. The value $H(d)$ is uniquely determined by $d$ in arithmetic. It is therefore fixed by $T$, even in the model where some smaller number moves. This gives a merely Cantorian number with a fixed arithmetic description from one SC parameter.

The theorem concerns the existence of a decider and its external standard time bound. It gives no method of extracting an NF proof of a time bound for an arbitrary implementation. A claim about the size of a numerical output alone would miss the cost of computing it.

## Background

- [Forster and Holmes, *Permutation Methods in NF and NFU*](https://randall-holmes.github.io/Papers/permslatest.pdf), especially Theorems 3.1–3.2 on counting and the cardinality of an initial segment.
- [McKenzie, *On the strength of a weak variant of the Axiom of Counting*](https://arxiv.org/abs/1601.04168), pp. 5–7, on the arithmetic interpretation and $T$. Here we use pure NF with definable pairing.
- [Enayat, *Finite NFU and Arithmetic*](https://arxiv.org/abs/2612.25495), Proposition I.2.10, for a related finite-set characterisation in the setting of finite NFU.
- [Libkin, *Elements of Finite Model Theory*](https://homepages.inf.ed.ac.uk/libkin/fmt/fmt.pdf), Chapter 3, for finite-round back-and-forth tests. The counting argument above allows an infinite ambient structure.
