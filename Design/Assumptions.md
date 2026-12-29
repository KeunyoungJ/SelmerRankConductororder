# Selmer 평균 및 rank 정리의 Lean 검증

각 정리의 가정과 외부 입력은 아래 표에 정리했다.

## 정리와 Lean 선언

[SelmerRankManuscript](../Lean/SelmerRankManuscript.lean)를 import한다. 아래 이름은 모두 `SelmerRank.HigherRecord` namespace에 있다. [실제 Lean 타입과 공리](../Data/Verification/Final-dependencies.log)는 로그 끝의 `#check` 및 `#print axioms` 출력에서 확인할 수 있다.

| 정리 | 선언 | 결론 |
|---|---|---|
| Selmer 평균 | [selmer_mean_by_conductor](../Lean/SelmerRankManuscript/ManuscriptGoals.lean#L24) | `MeanGoal`은 모든 cutoff에서 표본이 finite이고 충분히 큰 cutoff에서 nonempty임을 보인다. 모든 class의 level 2, 3, 4, 5 Selmer group이 finite이며 평균은 각각 $3,4,7,6$에 공통 $O_K(X^{-\delta_K})$ 오차로 수렴한다. |
| Sha finiteness를 쓰는 rank bound | [rank_bounds_with_sha_finiteness](../Lean/SelmerRankManuscript/ManuscriptGoals.lean) | `RankGoal`은 $B_K>0$인 극한과 평균 rank의 limsup 상계 $21/20-3B_K/10$을 준다. $r\le1,r=0,r=1$의 확률 liminf 하계는 각각 $19/24+B_K/12,3B_K/8,19B_K/40$이다. [average_lt_one](../Lean/SelmerRank/Targets.lean#L249)은 $B_K>1/6$의 귀결이다. |
| Vojta 가정 아래 rank bound | [relative_rank_orbit_conductor](../Lean/SelmerRank/OrbitConductor.lean) | Vojta inequality $(\mathrm V_K)$ 아래 `RankWithoutShaGoal`을 얻는다. $B_K>0$인 극한과 평균 rank 상계 $21/20-B_K/5$, rank zero 하계 $B_K/4$를 준다. Totally real field에서는 $21/20-3B_K/10,3B_K/8$로 강화된다. [average_lt_baseline](../Lean/SelmerRank/Targets.lean#L253)은 첫 상계의 strict 개선이다. |
| Closed-point inequality 아래 rank bound | [short_rank_from_closed_point](../Lean/SelmerRankManuscript/ShortFromVojta.lean) | 같은 결론에 [모든 K-section의 부등식](../Lean/SelmerRank/AllSections.lean)을 공급한다. 이 경로의 입력은 OpenAI의 closed-point statement와 아래의 일반 기하 결과다. |

### 표본과 계산

고정 number field $K$에서 [Targets](../Lean/SelmerRank/Targets.lean)의 `IsoClass`는 nonsingular short Weierstrass model의 $(u^4,u^6)$ quotient이다. [equationClassEquiv](../Lean/SelmerRank/CurveClasses.lean)는 이를 일반 Weierstrass isomorphism class와 연결한다. $(d^2,d^3)$ quotient인 `Orbit`에는 두 축도 포함한다. `sample`은 strict cutoff $N(E)<X$를 사용하고 class마다 weight 1을 준다. `matched`는 각 orbit의 sign별 count를 이용해 $2\min(n_+,n_-)$를 더한다. 평균, 확률, matching 모두 전체 표본의 크기로 나눈다.

| 주제 | 증명 경로와 역할 |
|---|---|
| Conductor | [LocalSwan](../Lean/SelmerRank/LocalSwan.lean), [local_conductor_complete](../Lean/SelmerRank/HigherSwanDyadicBound.lean#L80), [actualConductor_exponent_eq](../Lean/SelmerRank/ActualConductor.lean#L59), [candidateNorm](../Lean/SelmerRank/ConductorProduct.lean#L72). Local exponent의 finite support에서 conductor ideal을 만들고 absolute norm을 취한다. |
| Height와 cutoff | [CountingComparison](../Lean/SelmerRankManuscript/CountingComparison.lean)에서 degree normalization을 맞춘다. [ClosedPointApplication](../Lean/SelmerRankManuscript/ClosedPointApplication.lean)과 [Atlas](../Lean/SelmerRankManuscript/Atlas.lean)가 closed-point 부등식의 기하 조건과 실제 height를 연결한다. [actualHeightMoment](../Lean/SelmerRank/ActualMean.lean#L17)과 [actualFiniteCutoffs](../Lean/SelmerRank/ActualMean.lean#L24)에 전달한다. |
| Field count와 Selmer group | [bounded_field_count_epsilon](../Lean/SelmerRank/FieldCount.lean)에서 degree bound와 $M^\epsilon$ 오차를 얻는다. [SelmerClasses](../Lean/SelmerRank/Selmer.lean#L122)는 torsion cohomology의 모든 finite 및 infinite local Kummer 조건이다. [selmer_card_of_equiv](../Lean/SelmerRank/SelmerChange.lean#L119)로 대표 선택을 확인한다. [classRank](../Lean/SelmerRank/MordellWeil.lean#L33)는 $\mathbb Z$ 위의 rank이고 [finite generation](../Lean/SelmerRank/ActualMordellWeilMultiplication.lean#L40)을 사용한다. |
| Selmer 평균 | [unit_increment_two_brauer](../Lean/SelmerRank/HigherBrauerUnit.lean#L371), [unit_increment_three](../Lean/SelmerRank/HigherLowerIncrements.lean#L37), [unit_increment_four_direct](../Lean/SelmerRank/HigherDirectFour.lean#L120), [unit_increment_five](../Lean/SelmerRank/HigherIncrementFive.lean#L29)의 increment를 [actualMeanGoal_of_shells_actualMultiplication](../Lean/SelmerRank/ActualMultiplicationShellAnalysis.lean#L110)으로 조립한다. |
| Root number와 twist matching | [kramer_of_sign_identity](../Lean/SelmerRank/RootSignProduct.lean#L64)와 [root_sign_product](../Lean/SelmerRank/RootSignProduct.lean#L76)가 부호를 연결한다. [actualTwistCells_positive](../Lean/SelmerRank/ActualMatchingPositive.lean#L104)와 [matchingLimit](../Lean/SelmerRank/Targets.lean#L183)에서 유한 twist group의 결과를 전체 orbit에 전달한다. |
| Sha finiteness와 absolute parity | [SAVFiniteness](../Lean/SelmerRankManuscript/SAVFiniteness.lean), [두 primary subgroup의 finiteness](../Lean/SelmerRank/ActualMultiplicationAbsoluteRank.lean#L22), [rank_of_signed_shells](../Lean/SelmerRank/HigherSignedRank.lean#L29), [absoluteLimits](../Lean/SelmerRank/RankLimits.lean#L127). |
| Vojta inequality | [ManuscriptVojta](../Lean/SelmerRank/ManuscriptVojta.lean)에서 $v_0$를 먼저 고정한다. $n\ge3$과 rational $\eta>0$마다 proper closed set과 상수를 고른 뒤 모든 section에 적용한다. [marked_series_of_VK](../Lean/SelmerRank/HigherVKSpacing.lean#L131)와 [actualHeightMoment_series](../Lean/SelmerRank/HigherSeriesMoment.lean#L15)에 전달한다. |
| Relative parity | [actualKramerCorankNonsquare_of_extension_actualMultiplication](../Lean/SelmerRank/ActualMultiplicationCorankRank.lean#L277)과 [relativeParity_of_norm_formula](../Lean/SelmerRank/TwistNormParity.lean#L69)가 twist의 상대 parity를 준다. [relativeRank_of_shells_series](../Lean/SelmerRank/HigherSeriesRank.lean#L170)는 one-sided 상계로 결론을 얻는다. |

[독립 비교](../Lean/SelmerRank/ManuscriptVojta.lean#L18)는 두 blowup의 경계를 비교할 때 `CartierBlowupExists`를 사용한다. Sha finiteness 없는 두 rank 정리는 이 전제 없이 성립한다.

## 명시적 가정과 외부 입력

각 선언은 고정 $K$와 `[Field K] [NumberField K]`를 갖는다. 아래 표는 Lean의 명시적 전제와 문헌 근거를 연결한다.

| 적용 | 실제 인자 | 문헌 및 범위 |
|---|---|---|
| 공통 | [hP](../Lean/SelmerRank/HigherPotentialWild.lean#L13) | Freitas–Siksek, Lemma 4.3. Residue characteristic 2와 3에서 potentially multiplicative인 minimal model 두 개의 splitting squareclass가 같고 적어도 하나가 additive이면 conductor exponent가 같다. |
| 공통 | [C, hf](../Lean/SelmerRank/FieldCount.lean#L32) | Alpöge–Anonymous, `CountsFiveExponentials`의 `UnramifiedOutsideWith`. 고정 algebraic closure 안에 포함된 degree $d$ field를 discriminant support로 센다. `C = fiveExponentialsConstant`를 택한다. [정확한 타입 대조](FieldCount.lean)와 [결과](../Data/Statements/FieldCount.log). |
| 공통 | [hBW](../Lean/SelmerRank/QuarticArchResidueDiscrepancy.lean#L228) | Barroero–Widmer, Theorem 1.3. Bounded definable fiber의 lattice discrepancy에 대한 projection volume과 successive minima의 상계다. |
| 공통 | [hBrauer](../Lean/SelmerRank/HigherBrauerLine.lean#L20) | Csahók–Kutas–Montessinos–Zábrádi, Theorems 2.4와 2.6. 모든 completion에서 coboundary인 scalar 2-cocycle에 global boundary를 준다. |
| Closed-point inequality를 쓰는 세 정리 | `h : ClosedPointTruncatedBound`, [facts](../Lean/SelmerRankManuscript/Atlas.lean#L435) | OpenAI/math 고정판의 `closedPointTruncatedBound`와 일반 기하 정리 22개. `SourceFacts`는 line, height, positivity 및 smooth geometry의 일반 사실을 묶는다. 각 field의 출처와 적용 범위는 [Atlas.lean](../Lean/SelmerRankManuscript/Atlas.lean)에 기록되어 있다. |
| 두 rank | [R](../Lean/SelmerRank/RootNumbers.lean#L18), [hR](../Lean/SelmerRank/HigherRootBit.lean#L15), [hKT](../Lean/SelmerRank/RootSignProduct.lean#L53) | Cowland Kellock–Dokchitser, Theorem 2.3과 Plymen, (9)–(10)의 local sign 및 unramified twist. Dokchitser–Dokchitser, Proposition 3.3과 Theorems 1.5, 4.7의 local stability와 Kramer–Tunnell formula. |
| Sha finiteness를 쓰는 rank bound | [hgeom, hfin](../Lean/SelmerRankManuscript/SAVFiniteness.lean#L17) | Silverman, *The Arithmetic of Elliptic Curves*, 2판 III.2.3, III.3.1(c), III.3.6의 smooth cubic model과 addition. OpenAI/math `SAV.main : SAV.Theorem1_2`의 localization kernel finiteness. [SAVBridge.lean](../Lean/SelmerRankManuscript/SAVBridge.lean)에서 H¹와 local restriction의 대응을 확인할 수 있다. |
| Sha finiteness를 쓰는 rank bound | [hpar](../Lean/SelmerRankManuscript/ManuscriptGoals.lean) | Dokchitser–Dokchitser, Theorem 1.2. $K(E[2])$ 위의 2- 및 3-primary Sha finiteness에서 기저 $K$ 위의 rank parity를 얻는다. |
| Sha finiteness 없는 rank bound | [hK](../Lean/SelmerRank/KramerExtensionParity.lean#L19), [hGM](../Lean/SelmerRankManuscript/ShortFromVojta.lean) | Dokchitser–Dokchitser, Theorem 4.3의 quadratic extension 위 2-primary corank parity. Green–Maistret, Theorem 1.5와 Corollary 6.6의 totally real field 위 5-primary corank parity. |

Selmer 평균의 `negative`는 평균에 쓰이지 않는 부호 함수다. 두 rank에서는 `R.bit v W`를 실제 local sign의 bit로 지정하고 그 하나의 선택을 모든 관련 전제에 사용한다. `root_sign_product`는 그 sign의 곱과 matching의 부호를 비교한다. `R`의 법칙에서 analytic epsilon factor의 유일성을 주장하지 않는다.

외부 Lean 입력은 고정판의 **statement**로 사용했다. 실제 upstream proof 또는 comparator를 이 검사에서 실행하지 않았다. [Stoll의 variable change 이식본](../Lean/SelmerRank/StollVariableChange.lean)은 이 프로젝트의 빌드에서 검증하며 [원본 라이선스](Stoll-LICENSE.txt)를 따른다.

[재현 절차](../README.md#build-and-verify)
