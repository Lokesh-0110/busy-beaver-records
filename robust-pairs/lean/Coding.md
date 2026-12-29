# Coding countable relations in the Turing degrees

**R. Gutin** · Lean 4.19.0

[The theorem](Robust/Coding/Arity.lean) · [Multitape machines and representatives](Robust/Coding.lean) · [Axiom audit](Audit.lean)

For each finite arity $k$ there is a single formula $F_k$ of the order of the ordinary Turing degrees $D$ such that

$$
P\subseteq D^k\text{ is countable}
\quad\Longleftrightarrow\quad
\exists p\in D^{13+k}\ \forall x\in D^k\quad
\big(F_k(p,x)\leftrightarrow x\in P\big).
$$

The parameters depend on $P$. The formula depends only on $k$. The construction includes the empty relation and both relations of arity zero. The direct ternary formula uses just 13 parameters.

This is a self-contained proof of the coding theorem of [Slaman and Woodin, *Definability in Degree Structures*, Theorem 3.1.2](https://math.berkeley.edu/~slaman/talks/sw.pdf#page=29). It follows their idea in [Lemma 3.1.7](https://math.berkeley.edu/~slaman/talks/sw.pdf#page=30) of making two oracles agree at coding locations. The proof below uses a column construction of Fokina, Rossegger and San Mauro to fix all those locations in advance. We claim no priority for the theorem or the variation.

Dean Cureton, Anish Lakkapragada, Owen Parks and Manasseh Ahmed gave an earlier Lean formalisation in [*TuringJump*](https://github.com/deancureton/TuringJump/blob/a36f5b3e04f88cc7febc1432ed698d73374dd4c8/README.md). Their [coding theorem](https://github.com/deancureton/TuringJump/blob/a36f5b3e04f88cc7febc1432ed698d73374dd4c8/TuringJump/Coding/RelationCoding.lean#L37-L66) covers every finite arity $k$ with $4k+4$ parameters. Their [paired forcing conditions](https://github.com/deancureton/TuringJump/blob/a36f5b3e04f88cc7febc1432ed698d73374dd4c8/TuringJump/Coding/Paired/Conditions.lean#L11-L27) keep track of how many columns have been activated.

## Why store a second prefix?

Suppose we want to name a countable antichain $a_i$, with representatives $A_i$. Consider addresses $(i,A_i\upharpoonright m)$. An infinite set of addresses in column $i$ recovers $A_i$. But an infinite set could also consist of just the empty prefix from every column.

We adapt the column construction of Ekaterina Fokina, Dino Rossegger and Luca San Mauro from [*Measuring the complexity of reductions between equivalence relations*](https://doi.org/10.3233/COM-180100), [Lemma 2.5 and the proof of Theorem 2.4](https://arxiv.org/pdf/1806.10363#page=5). They label column $i$ with the $i$th element of an introreducible set representing $a_0$. An infinite set of distinct labels therefore computes $A_0$. Here we use prefixes as labels and require the two oracles to agree at every address of the form

$$
\big((i,A_0\upharpoonright i),(m,A_i\upharpoonright m)\big).
$$

If an infinite set of these addresses meets infinitely many columns, the first fields recover $A_0$. Otherwise some fixed column $i$ has unbounded prefix lengths, and the second fields recover $A_i$. The choice of $i$ need not be uniform. Conversely $A_i$ can produce all its own addresses because the first field is one fixed finite constant for this $i$.

In [Paths.lean](Robust/Coding/Paths.lean), a prefix at budget $m$ is a finite table of bits on the words in `words m`. These tables eventually include each binary word. The recovery lemma applies to any unbounded set of addresses computably enumerable relative to $Y$.

## Where a common answer can change

Let $K$ consist of these addresses. A free binary oracle supplies two channels. Read $G$ from the first channel. Read $H$ from the second except that on $K$ it copies $G$. Write $g,h$ for their degrees. We use the order condition

$$
\operatorname{Hit}_{g,h}(y)\iff
\exists w\ (w\le (y\vee g)\ \land\ w\le (y\vee h)\ \land\ w\nleq y),
$$

where $\vee$ denotes join. Every occurrence of $w\le (u\vee v)$ expands to the assertion that $w$ lies below every common upper bound of $u,v$.

Fix an upper bound $b$ for the $a_i$. We can choose the two channels so that

1. every $a_i$ satisfies Hit, and
2. if $y\le b$ satisfies Hit, some $a_i\le y$.

For the first assertion, read the shared bits on the addresses of column $i$. They form a real computable from either $A_i\oplus G$ or $A_i\oplus H$. Each proposed $A_i$-computable real can be defeated on a fresh address beyond any finite restriction.

For the second, fix $Y$ below $b$ computing none of the $A_i$, and fix two programs. Consider the event that the programs on $Y\oplus G$ and $Y\oplus H$ compute the same total real $W\nleq_T Y$. The real $W$ can vary from point to point. Suppose this event is dense in some finite cylinder.

Call a position outside the first channel's fixed prefix a **pivot** if two extensions differing just there give opposite convergent answers on some input of the first program. The position may still be coupled to the second channel.

* Pivots are enumerable in $Y$. Two finite runs with a common trial oracle, differing at the indicated bit, witness one. [Search.lean](Robust/Coding/Search.lean) proves this using bounded universal simulation. The enumeration never queries $K$.
* Every pivot belongs to $K$. Otherwise use density to obtain agreement close enough to preserve both first-channel runs, one before and one after the flip. Preserve the finite answering run of the second program. Flip the bit and use density once more. The second answer stays fixed while the first changes.
* Unbounded pivots therefore compute some $A_i$ from $Y$. If the pivots are bounded, hard-code a prefix covering them, taken from a point of the event. On each input search for any convergent first-channel extension of this prefix. Every answer obtained this way equals the answer at the chosen point.

The last step needs care because a program can diverge at an intermediate oracle. To connect two convergent runs, change one differing bit at a time up to the use of the target run. After each change choose a nearby total extension by density. Preserve the bits already settled and enough of the old computation that undoing the change restores its answer. A change of answer would give a pivot outside the fixed prefix. [Chain.lean](Robust/Coding/Chain.lean) formalises this argument.

Both alternatives contradict the choice of $Y$ or $W$. Thus the event is nowhere dense. Only countably many $Y$ lie below $b$, and there are countably many program pairs. [Generic.lean](Robust/Coding/Generic.lean) avoids all these events and the first family of failures simultaneously. [Coupled.lean](Robust/Coding/Coupled.lean) concludes that the minimal hits below $b$ give exactly the desired antichain. Each antichain costs three parameters $(b,g,h)$.

## From antichains to relations

For a list of triples $(x_i,y_i,z_i)$ choose a bound $b$ for all entries. [Markers.lean](Robust/Coding/Markers.lean) constructs markers $c_j$ with two properties.

* Each marker avoids the join of $b$ and any three other markers. A fresh bit of its column is invisible to those other columns.
* For $x\le b$, the meet of $x\vee c_j$ with $b$ exists and equals $x$. Indeed if a fixed real below $b$ could be computed from $x$ and a varying column densely on a cylinder by one program, searching finite convergences would already compute it from $x$.

Attach distinct markers to the three entries in each row. The three lists of tagged entries and the list of their row joins are four antichains. A row join bounds no tagged entry from another row. Decode a triple by finding three tagged entries below one coded row join and taking their meets with $b$. This handles repetitions of entries and whole rows. The shared base and four antichain codes use $1+4\cdot3=13$ degrees. [Relations.lean](Robust/Coding/Relations.lean) spells out the pure order syntax, including a way to disable the table.

For arbitrary $k$, give each selected row a distinct name $r_i$ and each coordinate a distinct tag $t_j$ disjoint from the row names. Put $(r_i,r_i,r_i)$ and all $(r_i,t_j,x_{ij})$ in one ternary table. A tuple is selected when one row witnesses its diagonal record and every requested entry. The diagonal record handles $k=0$. Conversely, even arbitrary parameters can only select tuples with each entry below the table's base. Every principal ideal is countable, so the formula always decodes a countable relation.

## Checking and using the proof

From the notes repository run

```sh
cd robust-pairs/lean
./verify.sh
```

The script builds the development and checks the audit with `--trust=0`. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. The proof imports no external degree-theoretic result.

* `Robust.Coding.arity_iff` gives both directions of the statement above.
* `Robust.Coding.subset_codes` and `graph_codes` give every subset of a bounded domain and every map on it, including maps whose range bound has not been specified.
* `Robust.Coding.relation_codes` works on any surjective system of names for binary languages. It uses the ordinary multitape relation `Robust.Classic.Turing` and identifies each coordinate up to mutual reducibility.

The clock classification needs lists of tuples of arities 1, 2 and 5. For its `CC.Relations` interface the following adapter supplies the three instances. The standalone proof above does not import the classification.

```lean
import Classification.Relations
import Robust.Coding

namespace CC

def directRelations (k : Nat) : Relations k where
  n := 13 + k
  f := Robust.Coding.arityFormula k
  codes := Robust.Coding.relation_codes Sep.Bin.lang
    (fun B => ⟨Sep.Bin.real B, Sep.Bin.to_lang B⟩)

def directCoding : SW :=
  ⟨directRelations 1, directRelations 2, directRelations 5⟩

#print axioms directCoding

end CC
```
