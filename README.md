# Selmer averages and ranks by conductor

This Lean 4 project formalizes conditional results on Selmer averages and algebraic ranks over a fixed number field $K$. The sample $\mathcal E_K(X)$ consists of $K$-isomorphism classes of elliptic curves with absolute conductor norm strictly less than $X$. Each class has weight one. [Proof paths](Design/Proofs.md)

## Main results

All four declarations belong to `SelmerRank.HigherRecord`.

| Result | Lean declaration | Conclusion |
| --- | --- | --- |
| Selmer averages | [selmer_mean_by_conductor](Lean/SelmerRankManuscript/ManuscriptGoals.lean#L24) | Mean sizes of the 2-, 3-, 4- and 5-Selmer groups with a power-saving error |
| Rank with Sha finiteness | [rank_bounds_with_sha_finiteness](Lean/SelmerRankManuscript/ManuscriptGoals.lean#L47) | Upper bound on the mean rank and lower bounds on the proportions of ranks 0, 1 and at most 1 |
| Rank under Vojta | [relative_rank_orbit_conductor](Lean/SelmerRank/OrbitConductor.lean#L57) | Mean rank and rank-zero bounds under the [Vojta inequality for sections](Lean/SelmerRank/ManuscriptVojta.lean#L66) |
| Rank from the closed-point bound | [short_rank_from_closed_point](Lean/SelmerRankManuscript/ShortFromVojta.lean#L29) | The same mean rank and rank-zero bounds using a closed-point inequality and geometric inputs |

The results include finiteness at every cutoff and eventual nonemptiness. Write $\mathbb E_X$ and $\mathbb P_X$ for the uniform mean and proportion on $\mathcal E_K(X)$. The Selmer theorem gives finite Selmer groups at levels 2 through 5 and, for some common $\delta_K>0$, the estimate

$$
\mathbb E_X\bigl(\#\operatorname{Sel}_2,\#\operatorname{Sel}_3,\#\operatorname{Sel}_4,\#\operatorname{Sel}_5\bigr)
=(3,4,7,6)+O_K(X^{-\delta_K}).
$$

For each quadratic twist orbit $j$, let $n_{j,+}(X)$ and $n_{j,-}(X)$ count classes in the sample with the two root numbers. The rank theorems prove that the fraction of classes in matched pairs has the positive limit

$$
B_K=\lim_{X\to\infty}\frac{\sum_j 2\min(n_{j,+}(X),n_{j,-}(X))}{\#\mathcal E_K(X)}>0.
$$

Let $r$ denote the algebraic rank over $K$. The rank bounds with Sha finiteness are

$$
\begin{aligned}
\limsup_{X\to\infty}\mathbb E_X r &\le \frac{21}{20}-\frac{3B_K}{10},\\
\liminf_{X\to\infty}\mathbb P_X(r\le 1) &\ge \frac{19}{24}+\frac{B_K}{12},\\
\liminf_{X\to\infty}\mathbb P_X(r=0) &\ge \frac{3B_K}{8},\\
\liminf_{X\to\infty}\mathbb P_X(r=1) &\ge \frac{19B_K}{40}.
\end{aligned}
$$

Both routes without Sha finiteness give

$$
\limsup_{X\to\infty}\mathbb E_X r\le\frac{21}{20}-\frac{B_K}{5},
\qquad
\liminf_{X\to\infty}\mathbb P_X(r=0)\ge\frac{B_K}{4}.
$$

For totally real $K$, these bounds improve to $21/20-3B_K/10$ and $3B_K/8$, respectively.

All four declarations take inputs for field counts, lattice discrepancy, Brauer restriction, and the wild potentially multiplicative conductor comparison. The rank declarations also take local root-number data, stability, and the Kramer–Tunnell sign identity. The first rank bound uses 2- and 3-primary Sha finiteness over $K(E[2])$ and absolute rank parity. The other two rank proofs use quadratic-extension parity at 2 and, for totally real fields, 5-primary Selmer parity. [Assumptions](Design/Assumptions.md#explicit-assumptions-and-external-inputs) · [Lean types and dependencies](Data/Verification/Final-dependencies.log)

## Build and verify

Use Git, Python 3.11 or later and [Elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and Mathlib to `v4.36.0-rc1`.

```sh
python3 -B scripts/verify.py
lake exe cache get
lake build SelmerRank
lake env lean -j1 -DwarningAsError=true --root=Lean Lean/SelmerRankChecks.lean
```

The first command checks the source hashes and archived logs. The build provides `import SelmerRank.OrbitConductor` for the rank bound under the Vojta hypothesis. The last command prints the axioms of the public declarations.

After building `SelmerRank`, run the live checker to validate the printed axioms of all 18,648 public declarations, compile the external statements and theorem modules, and check the four endpoint types and dependencies. The checker verifies the 80 OpenAI/math source blobs and applies a Lean 4.36 compatibility patch to five files in the output directory. With `--field-count` it also verifies and compiles the Alpöge et al. statement and checks the type comparison against the archived log. [Pinned OpenAI/math sources](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) · [Pinned field count statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/Statements/ClassGroupsAndFields.lean)

```sh
git clone https://github.com/openai/math.git ../math
git -C ../math checkout --detach 25d68c071b4859f800ddbe07a3d51f37830104d2
curl -fL -o .lake/ClassGroupsAndFields.lean \
  https://raw.githubusercontent.com/AndrewVSutherland/alpoge-anon-claude/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/Statements/ClassGroupsAndFields.lean
lake env python3 -B scripts/verify.py --source ../math/lean \
  --field-count .lake/ClassGroupsAndFields.lean --output .lake/statement-check
```

Use a fresh output directory for each run. To import `SelmerRankManuscript` in another file, prepend the output directory to the Lean search path.

```sh
lake env sh -c 'LEAN_PATH="$PWD/.lake/statement-check:$LEAN_PATH" lean --root=Lean Lean/SelmerRankManuscriptChecks.lean'
```

## License

The project uses the [Apache License 2.0](LICENSE). The [variable change proof](Lean/SelmerRank/StollVariableChange.lean) adapted from Michael Stoll's work retains its [original license](Design/Stoll-LICENSE.txt).
