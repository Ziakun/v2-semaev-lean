# Finite tests for valuations of summation polynomials over local fields

**Oleg Ziakun · V2 · Preprint dated 13 December 2026**

[Read the paper](publication_original/V2Paper.pdf) · [LaTeX source](publication_original/V2Paper.tex) · [Proof supplement](supplement/README.md) · [Finite checks](supplement/checks/README.md)

The paper asks how much information about valuations of Semaev summation polynomials can be recovered from congruences in just three and four variables. For elliptic curves with good reduction over finite extensions of $\mathbb{Q}_p$ at odd primes, two such relations at one precision determine the entire family of capped valuations up to a single isometry. The paper also studies first moments and local multiplicities.

## From T4 to V2

For a good prime $p>3$ and a short integral Weierstrass equation, take $n\ge 3$ integral abscissas with nonzero summation polynomial value $N$. Let $R$ count the ordered affine point tuples over the residue field with those abscissas and sum zero. Let $l$ count the positions at which the ordinate vanishes modulo $p$.

[T4, Theorem 1 (1)](https://github.com/Ziakun/t4-semaev-lean/blob/6fba42259c9d6b21fa5ad9deffef5dbfd7de7acd/docs/T4Paper.tex) gives $R \le 2v_p(N)$. Equation (4) of V2 accounts for the branch positions as well.

$$
\max(2,2^l)R \le 4v_p(N).
$$

For example, with four branch positions and at least one other position, a single representation gives a distinct one by simultaneous negation. Then $R\ge 2$, so $v_p(N)\ge 8$. See [the Lean statement](supplement/Solution.lean).

Section 12 describes the scope of the formal proofs and computations. Only selected results have Lean proofs. The [manuscript](publication_original/README.md) and [code](supplement/NOTICE) have separate licensing terms.
