# Reproducible finite checks

Run `bash checks/verify.sh` at the project root. All three suites must exit
successfully. They use Python with SymPy and mpmath (see [requirements.txt](requirements.txt)), Bash, awk, cmp and g++.
Do not run Python with optimizations, as the checks use assertions.
The included logs are expected results, not a substitute for rerunning the code.

| Entry point | Contents |
| --- | --- |
| `verify_audit.sh` | Recompute curve, residue-group, mass, convolution and mean tables in an empty temporary directory. Includes the small-field calculations in `audit/finite`. |
| `verify_R7.sh` | Check the exceptional ternary and quartic charts, threshold examples, ordinary deformations, tracked torsion and exact means. Reproduce the residue-grid and counting counterexample logs. |
| `verify_local.sh` | Recompute the univariate orders, residue-characteristic-two examples, cyclic minimum and representation length tests in §11. |

The last suite uses the following independent descriptions.

* `check/r8mult.py` uses addition over a quadratic extension and resultants at their prescribed degrees. A section point is a choice of the fixed multiset and a value of the varying abscissa.
* `check/dyadic8.py` evaluates integral Sylvester determinants, with first digits counted by permutation weights. The higher digits follow a prescribed rule.
* `check/cyclic.py` enumerates multiplicities of all allowed classes modulo the square of the prime for the listed lengths. It obtains the second layer by cyclic convolution and tests an explicit lift at the third layer. A separate check counts zero subsets in small abelian groups.
* `check/length.py` multiplies by the collinearity determinant in the algebra of three ordinate fibres. It compares elementary divisor orders with the valuation and with a direct count over the quadratic residue extension. The matrices use triples of distinct residue abscissas.

The grid contains symmetry-reduced tests. Ordered input counts, polynomial
evaluations, group elements and matrix counts are different units. No total
over these categories is used as a sample size. These are finite consistency
tests. General statements depend on the mathematical proofs.
