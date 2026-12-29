# Defining Turing reducibility in the polynomial-time degrees

[Essay](README.md) · [The independent argument about growth](Growth.md) · [Lean formalisation](lean/README.md)

Can the order given by *efficient* oracle computation tell us which sets are computable with no time bound at all? [Shore and Slaman](https://doi.org/10.1016/0304-3975(92)90078-T) raised this question in 1992 (p. 283). The argument here works over an arbitrary base oracle.

**Main result.** In the polynomial-time Turing degrees of **all** languages, ordinary Turing reducibility on representatives has a parameter-free first-order definition. With join in the language, the definition is existential-universal. It follows that the order alone determines which degrees consist of decidable languages.

**Verification.** The [Lean theorem](lean/Robust/ClassicDegrees.lean) uses [deterministic multitape oracle Turing machines](lean/Robust/Classic.lean) and has no extra hypotheses. Lean also checks [both equivalences with the original verifier model](lean/MachineModel.md). The proof uses arbitrary shared oracles. The stronger tally refinement and the later result on total search problems are outside the formalisation.

## 1. A uniform choice from a nonuniform hypothesis

Use upper-case letters for languages over the binary alphabet, identifying them with their characteristic functions. Write $\oplus$ for tagged union, and use lower-case letters for polynomial-time Turing degrees. The join $a\vee b$ is the degree of $A\oplus B$. Write $K_d(a,b)$ for the formula

$$
\forall z,w\ \big[(d\le z\ \land\ w\le a\vee z\ \land\ w\le b\vee z)
\ \Longrightarrow\ w\le z\big].
$$

Thus the common lower bounds of $a\vee z$ and $b\vee z$ are exactly the degrees below $z$, whenever $z\ge d$. If $a,b>d$, call this a *robust minimal pair over* $d$. The formula makes sense even when general meets need not exist.

**Choice theorem.** For arbitrary $D,A,B$ the following conditions are equivalent.

1. Some deterministic polynomial-time algorithm with oracle $D$, given independent inputs $x,y$, returns either $(0,A(x))$ or $(1,B(y))$.
2. $K_d(a,b)$ holds. Equivalently, for every shared oracle $Z$,

$$
\mathsf P^{D\oplus A\oplus Z}\cap\mathsf P^{D\oplus B\oplus Z}
=\mathsf P^{D\oplus Z}.
$$

3. For every pair of tally languages $Z,L$, membership of $L$ in both classes on the left implies its membership on the right. A tally language is a subset of $1^*$.

If $A,B\le_T D$, it suffices in condition 3 to use tally $Z,L$ computable in $D$. The subscript $T$ with no time restriction denotes ordinary Turing reducibility.

### From choice to all shared oracles

Take two clocked oracle machines deciding the same language, one with private oracle $A$, the other with $B$. Simulate them with $D,Z$. Answer shared queries directly. When both machines are blocked on private queries, run the choice algorithm and advance the indicated machine. Stop when either machine halts.

Every answer supplied is correct. The total number of choices is bounded by the sum of the two polynomial time bounds, and every query has polynomial length. This proves condition 2, which implies condition 3. The equivalence with the order formula uses that every $z\ge d$ is the degree of $D\oplus Z$ for some $Z$.

### From tally tests to one algorithm

Fix $D,A,B$. For each $n\ge0$, independently choose a record

$$
(x_n,y_n,p_n),\qquad |x_n|,|y_n|\le n,\qquad
p_n=A(x_n)\mathbin{\mathrm{xor}} B(y_n).
$$

Take the ordinary product of these nonempty finite discrete spaces. We include **every** sequence of valid records. Encode a sequence in a tally oracle $Z$ as follows. Encode $x$ of length at most $n$ by the $n+1$ bits $x1\,0^{n-|x|}$. The last $1$ is the delimiter. Store both codes followed by $p_n$ at unary lengths $(n+1)^2$ through $(n+2)^2-1$. This gives exactly $2n+3$ bits. Set unused bits to zero.

Define $L_Z(1^n)=A(x_n)$, rejecting non-unary inputs. Reading a block takes polynomial time in $n+1$. The $A$ machine reads off the answer with one private query. The $B$ machine uses $B(y_n)\mathbin{\mathrm{xor}}p_n$. Hence by condition 3, for every valid sequence some polynomial-time machine with $D,Z$ decides $L_Z$.

For each polynomially clocked machine, consider the sequences on which it is correct on every input. This is closed. An error is witnessed by the target record and the finitely many records read in the computation. Fixing those records preserves the error. The countably many closed sets cover a nonempty compact metric space. By Baire's theorem, some machine $M$ works on **every completion of a finite prefix** of $\ell$ records.

For inputs $x,y$, take $n=\max(\ell,|x|,|y|)$. Retain the prefix. At every free position except $n$ use the pair of empty words and its correct parity. At $n$ try $(x,y,0)$ and $(x,y,1)$ in turn. Run $M$ on $1^n$ in both simulations and call its answer bits $u,v$. Use an explicit clock and a default bit on timeout.

The prefix and the default parity are finitely many constants. Even if $A$ and $B$ are undecidable, we can simulate every query to each proposed $Z$ in polynomial time with those constants and the two inputs. We retain access to $D$. Only the run for the true parity is promised correct.

- If $u=v$, then $A(x)=u$. Return $(0,u)$.
- If $u\ne v$ and the true parity is zero, $B(y)=A(x)=u$. If it is one, $B(y)=1-A(x)=1-v=u$. Return $(1,u)$.

This proves condition 1. The argument produces the existence of a machine. It does not require an effective way of identifying the successful prefix from the degree relation.

### Effective witnesses when the private oracles are decidable in the base

Suppose choice fails. For each machine its open failure set is dense, since a prefix on which it always succeeded would give the preceding algorithm. If $A,B\le_T D$, extend a finite prefix successively to defeat each clocked machine. Require each extension to be strictly longer. Search using $D$ through finite valid extensions and inputs, checking that the target and all queried records lie in the extension and the machine errs. We can restrict to machines rejecting non-unary inputs.

Density and finite use guarantee termination at every stage. The union is computable in $D$ because the prefix lengths tend to infinity. Both $Z$ and $L_Z$ are then computable in $D$, proving the restricted assertion.

## 2. Recovering unbounded computation

For arbitrary languages $X,D$ of polynomial-time degrees $x,d$, we claim

$$
\begin{aligned}
X\le_T D\ \Longleftrightarrow\quad &x\le d\quad\text{or there exist }a_0,a_1,a_2,a_3>d\text{ such that}\\
&x\vee d=a_0\vee a_1\vee a_2\vee a_3,\\
&K_d(a_0,a_2)\ \land\ K_d(a_1,a_3).
\end{aligned}
$$

Ordinary reducibility is well defined on these degrees since any polynomial-time Turing reduction is a Turing reduction.

**From pairs to computability.** Suppose $K_d(a,b)$ with $a,b>d$. Given $u$, run the choice algorithm for $A,B$ on $(u,v)$ for successive words $v$ until it answers $A(u)$. If it never did, hard-coding that $u$ would give a polynomial-time $D$-oracle algorithm for $B$, contradicting $b>d$. Thus $A\le_T D$, and symmetrically $B\le_T D$. This proves the reverse implication of the formula by taking a finite join.

**From computability to pairs.** Suppose $X\le_T D$ and $X\notin\mathsf P^D$. Fix a $D$-oracle decider for $X$, with no time bound, and enumerate all polynomially clocked $D$-oracle deciders $M_e$. Each errs about $X$ at arbitrarily large lengths, since finitely many errors can be repaired.

Partition all lengths into consecutive blocks $[s_k,s_{k+1})$, starting with $s_0=0$. Block $k=4e+i$, for $0\le i<4$, has colour $i$. Run a fixed deterministic oracle routine given $k,s_k$ and, if applicable, $s_{k-1}$.

1. Record $X(u)$ for every word with length in the preceding block. Skip this at $k=0$.
2. Find a word $u$ with $|u|\ge s_k$ on which $M_e^D$ errs about $X$. Write the word out explicitly on a fresh tape.

If the routine takes $r_k$ steps, including all computation and writing, set $s_{k+1}=s_k+1+r_k$. Both operations terminate. Since $|u|\le r_k$, the error lies in block $k$.

Let $X_i$ agree with $X$ on lengths of colour $i$ and be zero elsewhere. To find the colour at $t$, reconstruct the blocks in order. For each $s_k\le t$, run its routine for at most $t-s_k$ steps. If it has not finished, $t$ lies in that block. If it has finished, its runtime determines the next endpoint. Use the convention that a routine takes at least one step. There are at most $t+1$ routines, each simulated for at most $t$ steps. With $D$, this replay costs polynomial time in $t+1$, even if we retain every record written. It never constructs a huge endpoint in advance.

Every $M_e^D$ fails on each $X_i$ at its scheduled witness. Thus $a_i=\deg_{\mathrm{pT}}(X_i\oplus D)>d$. The polynomial-time colour test with $D$ puts each $X_i$ in $\mathsf P^{X\oplus D}$. Their union recovers $X$, so the four degrees join to $x\vee d$.

On a pair of queries of maximum length $t$, only the current and preceding blocks may still lack recorded answers through $t$. Their colours are adjacent modulo four. If the current colour is $0$, for instance, the only possible outstanding colours are $3,0$. Colours $1,2$ are available. In general at least one member of each opposite pair can answer its query from the completed records or by returning zero outside its mask. Queries to the tagged $D$ component are immediate. Apply the choice theorem to the pairs $(0,2)$ and $(1,3)$. This proves the formula.

**Consequences.** With join as a function symbol, the formula is $\exists\forall$. Least upper bounds are definable from the order, so no parameters or extra structure are needed for first-order definability. Taking $d$ least defines the recursive degrees. Factoring by mutual ordinary reducibility recovers the ordered Turing degrees.

Two robust pairs are sometimes necessary. [Downey's nondiamond theorem](https://homepages.ecs.vuw.ac.nz/~downey/publications/non.pdf#page=2), Theorem 1.1, gives a nonzero recursive degree which cannot be the join of even one ordinary minimal pair. All degrees below a recursive degree have recursive representatives, so the same obstruction applies here.

## 3. A search-problem consequence

Call a search problem $R$ total if each string $x$ has a nonempty set of valid answers $R(x)$. There is no output length restriction in this definition. Write $F\sqcap G$ for the problem on independent inputs $x,y$ whose allowed outputs are $(0,u)$ for $u\in F(x)$ and $(1,v)$ for $v\in G(y)$. This is the meet under polynomial-time many-one reductions with input-aware postprocessing. It reduces to either factor. A common lower problem pairs its two queries and uses the tag to select the corresponding postprocessor.

**Proposition.** Every total problem with decidable graph and no polynomial-time choice function bounds two such problems strictly below it whose meet has a polynomial-time choice function.

Use the block construction above without an oracle, replacing the deciders by polynomially clocked transducers. Record a valid output for each word in the previous block by exhaustive search. Totality and decidability guarantee termination. In the second step seek a word on which the transducer gives an invalid answer. Again a finite table could repair finitely many failures.

For each colour retain $R$ on its lengths and use the singleton answer set $\{0\}$ elsewhere. Each masked problem reduces to $R$ by asking the same question and keeping or replacing the response. Each defeats every transducer. Choose the opposite colours $0,2$. Replay produces one valid answer in polynomial time, including the cost of writing it. Neither masked problem can be equivalent to $R$, since then the meet would have the degree of the other hard problem. If the starting problem has a polynomially balanced graph in P, so do the two masks.

## 4. Closest precedents

- [Pauly, Question 45](https://arxiv.org/pdf/1102.3151#page=25) asks for meet-irreducibility of the least nonempty search degree. [Ben-David and Ebtehaj](https://arxiv.org/pdf/2611.25046#page=10) give the negative answer in substance just before Question 1.7, via long outputs. Their Definition 2.10 gives the tagged meet. The proposition above applies below every hard total problem with decidable graph, including those with one-bit answers.
- [Ambos-Spies, Lemma 3.4 and Corollary 3.5](https://doi.org/10.1016/S0019-9958(85)80020-6) give earlier examples with a shared recursive oracle. The gap estimates in the proof already suffice to select a Boolean answer for those examples. See also [Nies, Lemmas 6.2.5, 6.2.7 and 6.2.10](https://arxiv.org/pdf/1308.6399#page=81) for the supersparse construction.
- In the enumeration degrees Kalimullin characterises robust minimal pairs by a separation condition. Cai, Ganchev, Lempp, Miller and Soskova characterise nonzero total enumeration degrees as joins of maximal robust minimal pairs. See [Soskova's survey, Theorems 3.6 and 3.10](https://people.math.wisc.edu/~soskova/preprints/SurveyLSoskova.pdf#page=11).
- [Slaman's ICM survey, p. 312](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1990.1/ICM1990.1.ocr.pdf#page=400) announced biinterpretability with second-order arithmetic using parameters. The formula above is parameter-free. It addresses the broad definability issue raised by Shore and Slaman. It does not test their specific extension-of-embeddings proposal.

The separation parallel is exact at the level of predicates. Put $G_A=\{(x,i):i=A(x)\}$ and similarly for $B$, taking complements in the space of word-bit pairs. A choice algorithm yields a $\mathsf P^D$ set containing $G_A\times G_B$ and disjoint from $\overline{G_A}\times\overline{G_B}$ by checking the proposed bit on the chosen side. Conversely, evaluate such a separator on the bit guesses $(1,1)$ and $(1,0)$ for inputs $x,y$. The guess of correct parity has both bits right or both wrong, so the corresponding separator output equals $A(x)$. Apply the same two-run rule as in the choice theorem.
