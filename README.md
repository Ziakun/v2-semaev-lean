# Can a test on triples tell us what happens with a hundred inputs?

An elliptic curve has a rule for adding points. There is a way to study
when the sum is zero using just the x-coordinates. Feed them into a
formula called a *summation polynomial* and see how many times a prime
such as 5 divides the result.

Now imagine comparing two curves. Do they give the same pattern of
divisibility for every list of three or more inputs? There are infinitely
many lists to compare. Yet we can settle the question by asking about
triples alone. For each triple, **is the result divisible by 25?**

For curves that remain smooth when we do arithmetic modulo 5, we only
need to try inputs from 0 to 24. The key is how we match the inputs on
one curve with those on the other.

This repository contains the paper *Finite tests for valuations of summation
polynomials over local fields* (V2) by **Oleg Ziakun**, dated 13 December
2026, and Lean proofs of selected results.

[Read the paper (PDF)](docs/V2%20Paper.pdf) · [LaTeX source](docs/V2Paper.tex) · [Lean proofs](supplement/README.md) · [Finite checks](supplement/checks/README.md)

- **Preprint** on [Hexagon (2612.02872v1)](https://hexagonmath.org/2612.02872v1)
- **Lean proofs and finite checks** on [Zenodo (DOI 10.5281/zenodo.25372315)](https://doi.org/10.5281/zenodo.25372315)

## Three inputs, one yes-or-no question

Take the curve $y^2=x^3-x$. Fix the first two inputs at 0 and 1.
The three-input polynomial then has a simple rule. Add 1 to the third
input and square the result.

$$
S_3(0,1,z)=(z+1)^2.
$$

Try changing the third number.

| Third input | Result | Divisible by 25? | How many factors of 5? |
| ---: | ---: | :---: | ---: |
| 1 | 4 | No | 0 |
| 4 | 25 | Yes | 2 |
| 24 | 625 | Yes | 4 |
| −1 | 0 | Yes | Infinitely many |

The last column is called the **valuation**. For example, 625 is
$5\cdot5\cdot5\cdot5$. Every power of 5 divides zero, so we give zero
an infinite valuation.

Now look at 24 and −1. They have the same remainder after division by 25.
The yes-or-no test treats them alike, even though their valuations differ.
How can a test that loses this much information tell us anything about
higher powers of 5?

## The pattern across all triples

Let all three inputs vary. There are $25^3=15{,}625$ ordered triples of
remainders, including repeats. On our curve, exactly **1,200** give a
yes. Keep the list of **which** triples pass. The total alone leaves
out how the triples fit together.

Make the same list for a second curve. Can we pair up the 25 labels on
one curve with the 25 labels on the other while following two rules?

1. If two labels have the same remainder after division by 5, their
   partners must too. For example, 4 and 24 must go to two labels that
   also differ by a multiple of 5.
2. Use the same pairing in all three positions. Every yes must stay a
   yes, and every no must stay a no.

**If we can do this, the two curves agree at every precision.** We can
find one matching that preserves how many factors of 5 appear in each
result, including for lists of a hundred inputs. It preserves exact
zeros too. If no pairing passes both tests, the curves differ.

The full matching respects remainders at every level. Two inputs agree
modulo 5, 25, 125 or any higher power of 5 exactly when their partners
do. Mathematicians call such a matching an *isometry*. It may differ
from the pairing we first found modulo 25.

This answers a question about two whole patterns. To find the exact
valuation for a particular triple, we may still need more digits of
its inputs.

## What else does the paper show?

**Does this work for primes other than 5?** Yes. For any odd prime $p$,
the same comparison works modulo $p^2$ for curves with good reduction
over the $p$-adic numbers. Good reduction means that the curve stays
smooth modulo $p$.
Working modulo $p$ alone can miss a difference. A $p$-adic integer
records compatible remainders modulo $p$, $p^2$, $p^3$ and so on.

**What if we have a larger number system?** Over a finite extension of
the $p$-adic numbers, we may need both triples and quadruples. The paper
gives a finite precision at which these two tests settle the full
comparison. At any chosen precision, the two tests already determine
all valuations up to that precision, with higher values counted at the
cutoff.

**What if we only care about averages?** Choose each input independently
and uniformly, so that each possible remainder at a given precision is
equally likely. Once we fix the number of possible remainders at the
first level, the average valuation for triples determines the average
for every longer list.
Two curves can agree on these averages and still give different patterns
of yes and no.

## How V2 improves the count in T4

Go back to the row where the inputs are **0, 1 and 4**. This time,
keep only the remainder after division by 5. Which points on the curve
have these x-coordinates, and how many ways can they add up to zero?

| x-coordinate | Remainder of x³ − x modulo 5 | Possible y-coordinate modulo 5 |
| ---: | ---: | ---: |
| 0 | 0 | 0 |
| 1 | 0 | 0 |
| 4 | 0 | 0 |

The three points lie on the line $y=0$. By the addition rule for an
elliptic curve, three distinct points on this line add up to the zero
point of the curve. There is **exactly one** solution in the prescribed
order.

Our [earlier paper, T4](https://hexagonmath.org/2612.02823v1), bounds
the number of solutions by twice the valuation. The result was 25, so
the valuation is 2 and T4 allows up to **four** solutions.

V2 also counts the positions where $y=0$. At such a position, called a
*branch*, changing the sign of $y$ gives the same point. All three
positions here are branches. With that information, **V2 lowers the
upper bound from four to one**, exactly the count we found by hand.

## From the paper to the proofs

Lean is a proof assistant that checks each step of a mathematical
argument. The main recognition theorems and the result about averages
have proofs in the paper. The Lean supplement proves the sharper
prime-field bound and several consequences, along with selected steps
from other arguments.

| Result | Where to find it |
| --- | --- |
| Comparing all lengths using finitely many tests | [Theorems 1.1 and 1.2 in the paper](docs/V2%20Paper.pdf) |
| Comparing all lengths at a fixed precision | [Theorem 9.1](docs/V2Paper.tex#L561) |
| One average determines every average | [Theorem 10.4](docs/V2Paper.tex#L797) and [finite counts in Lean](supplement/V2/Counts.lean) |
| Sharper bound for fixed x-coordinates | [Equation (4)](docs/V2Paper.tex#L140), [Lean statement](supplement/Solution.lean#L11) and [proof](supplement/V2Sharp.lean#L405) |
| Divisibility and the case of four branches | [V2.necessaryDivisor](supplement/Solution.lean#L24) and [V2.fourBranches](supplement/Solution.lean#L74) |

<details>
<summary>The precise counting bound</summary>

Fix integers $A,B$ and the curve $y^2=x^3+Ax+B$. Take a prime $p>3$
that does not divide $4A^3+27B^2$. This is the good reduction condition
for this equation. Fix $n\ge 3$ integer x-coordinates in order, allowing
repetitions.

Let $R$ be the number of ordered choices of points modulo $p$ with those
x-coordinates and sum zero. Let $l$ count positions where
$x_i^3+Ax_i+B$ is zero modulo $p$. For a nonzero summation polynomial
value $N$, equation (4) gives

$$
\max(2,2^l)\cdot R \le 4\cdot v_p(N).
$$

In our example, $l=3$ and $v_5(25)=2$. This gives $8R\le 8$.

With exactly four branch positions and at least one other position,
negating all the points turns any solution into a second one. Then
$R\ge 2$ and $p^8$ divides the result whenever a solution exists.

</details>

<details>
<summary>Check the 1,200 triples with Python</summary>

For this curve, Section 2 gives the formula below. The loop tries every
ordered triple of remainders, including triples with repeated entries.

```python
from itertools import product

def s3(x, y, z):
    return (x*y + x*z + y*z + 1)**2 - 4*(x + y + z)*x*y*z

triples = product(range(25), repeat=3)
print(sum(s3(*t) % 25 == 0 for t in triples))  # 1200
```

</details>

## Reproducing the checks

From the repository root, use Lean 4.35.0 and the pinned dependencies
in the [Lake manifest](supplement/lake-manifest.json).

```sh
cd supplement
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

See the [proof supplement](supplement/README.md) for the scope of the
formalization and the [finite checks](supplement/checks/README.md) for
the separate numerical experiments. The [source records](supplement/provenance/)
document the parts adapted from T4. The [code licence](supplement/LICENSE)
and [notices](supplement/NOTICE) apply to the code. The manuscript is a
separate work.
