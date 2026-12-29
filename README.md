# Selmer averages and ranks by conductor

This Lean 4 project studies elliptic curves over a fixed number field $K$. Each $K$-isomorphism class with absolute conductor norm less than $X$ has weight one. The theorem signatures specify the mathematical assumptions and external inputs. See the [external inputs](Design/Assumptions.md#명시적-가정과-외부-입력) and [proof paths](Design/Proofs.md).

## Main results

All four declarations belong to `SelmerRank.HigherRecord`.

| Result | Lean declaration | Conclusion |
| --- | --- | --- |
| Selmer averages | [selmer_mean_by_conductor](Lean/SelmerRankManuscript/ManuscriptGoals.lean#L24) | The mean sizes of the 2-, 3-, 4- and 5-Selmer groups are $3,4,7,6$ up to a common error $O_K(X^{-\delta_K})$ for some $\delta_K>0$. |
| Rank with Sha finiteness | [rank_bounds_with_sha_finiteness](Lean/SelmerRankManuscript/ManuscriptGoals.lean#L47) | The limsup of the mean rank is at most $21/20-3B_K/10$. The theorem also bounds the proportions of ranks 0, 1 and at most 1 from below. |
| Rank under Vojta | [relative_rank_orbit_conductor](Lean/SelmerRank/OrbitConductor.lean#L57) | Under the [Vojta inequality for sections](Lean/SelmerRank/ManuscriptVojta.lean#L66), the mean rank has limsup at most $21/20-B_K/5$ and the rank-zero proportion has liminf at least $B_K/4$. |
| Rank from the closed-point bound | [short_rank_from_closed_point](Lean/SelmerRankManuscript/ShortFromVojta.lean#L29) | The same bounds follow from a closed-point inequality and geometric inputs. |

Within each quadratic twist orbit, pair as many classes of opposite root numbers as possible. The rank results prove that the fraction of classes in these pairs has a positive limit $B_K$. For totally real fields, both bounds without Sha finiteness improve the two bounds to $21/20-3B_K/10$ and $3B_K/8$.

The first rank bound uses 2- and 3-primary Sha finiteness over $K(E[2])$ and absolute rank parity. The other two rank proofs use relative parity without Sha finiteness. The [endpoint log](Data/Verification/Final-dependencies.log) records the full types and dependencies.

## Build and verify

Use Git, Python 3.11 or later and [Elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and Mathlib to `v4.36.0-rc1`.

```sh
python3 -B scripts/verify.py
lake exe cache get
lake build SelmerRank
lake env lean -j1 -DwarningAsError=true --root=Lean Lean/SelmerRankChecks.lean
```

The first command checks the source hashes and archived logs. The build provides `import SelmerRank.OrbitConductor` for the rank bound under the Vojta hypothesis. The last command prints the axioms of the public declarations.

For the three declarations that use the closed-point bound, obtain the pinned [OpenAI/math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) sources in a new sibling directory. The checker verifies 80 source blobs, patches five imports in a separate copy and compiles the statement and bridge modules. It compares the resulting types, dependencies and axioms with the archived logs.

```sh
git clone https://github.com/openai/math.git ../math
git -C ../math checkout --detach 25d68c071b4859f800ddbe07a3d51f37830104d2
lake env python3 -B scripts/verify.py --source ../math/lean --output .lake/statement-check
```

Use a fresh output directory for each run. To import `SelmerRankManuscript` in another file, prepend the output directory to the Lean search path.

```sh
lake env sh -c 'LEAN_PATH="$PWD/.lake/statement-check:$LEAN_PATH" lean --root=Lean Lean/SelmerRankManuscriptChecks.lean'
```

## License

The project uses the [Apache License 2.0](LICENSE). The [variable change proof](Lean/SelmerRank/StollVariableChange.lean) adapted from Michael Stoll's work retains its [original license](Design/Stoll-LICENSE.txt).
