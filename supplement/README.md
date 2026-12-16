# Proofs and finite checks for V2

**Finite tests for valuations of summation polynomials over local fields**

Oleg Ziakun · Preprint dated 13 December 2026 · Section 12

The accompanying PDF has SHA-256 `caebcb600dd0842d22a88db8a875dbd68ceec8aa6329b3001fb872d9199d5f64`.

## Reading the sources

| Paper | Source | Scope |
| --- | --- | --- |
| §2, equation (4) | [V2Sharp.lean](V2Sharp.lean#L405) | `V2Final.explicit` counts actual point tuples and includes the first branch position. |
| §12, formal statements | [Solution.lean](Solution.lean) | `V2.representationBound` states the inequality for good short integral models, prime $p>3$, $n\ge3$, integral abscissas and a nonzero evaluation. `V2.necessaryDivisor` also handles zero. `V2.fourBranches` gives the four-branch consequence. |
| §10 | [Counts](V2/Counts.lean) | Finite tuple counts used in Theorem 10.4. |
| Selected steps | [ThreeCharts](V2/ThreeCharts.lean), [FirstLayer](V2/FirstLayer.lean) and [other modules](V2/) | Algebraic steps over the field of three elements, characteristic-two cancellation, counting and other supporting arguments. |
| §12, computations | [Finite checks](checks/README.md) | Programs, data and stored comparison outputs. |

The full divisor identity over local fields, deformation and recognition arguments, measure-theoretic steps of §10 and geometric and extremal results of §11 lie outside the formal verification described in the paper.

## Source selection

This is a reconstruction of the preprint's supplement from the earliest preserved cumulative snapshot, `V2_Lean_L01.zip` (SHA-256 `45e64a183bcc086606420e151a944f50fb32f2aefeca0ba496953c4368ea4212`). The [index](declarations.tsv) retains the 111 entries tagged `T4/V2` in `repo/docs/LeanL01.tsv`, with line numbers in their original files. The 13 files containing those entries, [T4Local.lean](T4Local.lean) and all 46 prerequisite modules retain their original bytes. The [finite checks](checks/) are the original suite identified in the snapshot's coverage report.

The cumulative audit target and proofs added after the preprint are excluded. The only edits to the snapshot's Lake configuration remove that target from the default list and library definitions. This README, the filtered index and the checksum list were prepared for this distribution.

The paper cites [T4, Theorem 1](https://raw.githubusercontent.com/Ziakun/t4-semaev-lean/6fba42259c9d6b21fa5ad9deffef5dbfd7de7acd/docs/T4%20Paper.pdf). The code derives from the [T4 source snapshot](https://github.com/Ziakun/t4-semaev-lean/tree/532d4233164158692e718aed01cecd6554fdef5f). The [extraction record](provenance/extract.json) documents four excerpts, including one change from `letI` to `let`. The [source inventory](provenance/selected_sources.tsv) includes 46 complete modules and two additional source files used for excerpts. No separate T4 checkout is needed.

## Checking the package

Run `sha256sum -c SHA256SUMS` in this directory to check the files. A Lean build requires Lean 4.35.0, Lake, Git and the external packages pinned in [lake-manifest.json](lake-manifest.json), including Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```bash
lake exe cache get
lake build
```

To use the public statements, write `import Solution`. For the separate computations, see [checks/README.md](checks/README.md). Packaging checks covered file integrity, local imports and provenance. The Lean build and numerical suites were not rerun during packaging.

See [LICENSE](LICENSE), [NOTICE](NOTICE) and [upstream notices](provenance/T4/). The code licence does not extend to the paper.
