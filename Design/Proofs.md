# Selmer 평균과 rank의 증명 경로

[정리와 가정](Assumptions.md)에서 각 인자의 출처와 적용 범위를 확인할 수 있다. 네 정리는 모두 `SelmerRank.HigherRecord` namespace에 있다.

## 진입점

`import SelmerRank.OrbitConductor`로 Vojta 가정을 쓰는 경로에 접근할 수 있다. Closed-point inequality를 쓰는 세 정리를 읽으려면 [외부 statement 준비](../README.md#build-and-verify) 후 `import SelmerRankManuscript`를 사용한다. [Lake 설정](../lakefile.toml)의 기본 대상은 `SelmerRank`다. [검사기](../scripts/verify.py)가 만든 출력 경로는 이후 별도 파일을 검사할 때도 `lake env`의 `LEAN_PATH` 앞에 넣는다.

| 목표 | 선언 | 주요 연결 |
|---|---|---|
| Selmer 평균 | [selmer_mean_by_conductor](../Lean/SelmerRankManuscript/ManuscriptGoals.lean#L24) | [mean_orbit_conductor](../Lean/SelmerRank/OrbitConductor.lean#L21)에서 실제 conductor와 level 5의 local point를 공급한다. [mean_of_brauer_quartics](../Lean/SelmerRank/HigherBrauerMean.lean#L26), [shell 조립](../Lean/SelmerRank/ActualMultiplicationShellAnalysis.lean#L110), [increment의 평균](../Lean/SelmerRank/IncrementMean.lean#L49)을 거친다. Level 4에서 $S_4-S_2$에 $S_2$를 더하고 네 평균 $3,4,7,6$에 공통인 양의 오차 지수를 얻는다. |
| Sha finiteness를 쓰는 rank bound | [rank_bounds_with_sha_finiteness](../Lean/SelmerRankManuscript/ManuscriptGoals.lean#L47) | [point_sha_finiteness_of_sav](../Lean/SelmerRankManuscript/SAVFiniteness.lean#L45)가 $K(E[2])$에서 필요한 finiteness를 공급한다. [rank_of_signed_shells](../Lean/SelmerRank/HigherSignedRank.lean#L29)에서 level 5의 signed cell 결과를 사용하고 [absoluteLimits](../Lean/SelmerRank/RankLimits.lean#L127)에서 평균 rank와 세 확률을 함께 추정한다. |
| Sha finiteness 없는 rank bound | [relative_rank_orbit_conductor](../Lean/SelmerRank/OrbitConductor.lean#L57) | [ManuscriptVojta](../Lean/SelmerRank/ManuscriptVojta.lean#L66) 아래 [relative_rank_of_fisher_formula_of_VK](../Lean/SelmerRank/HigherVKGoals.lean#L31)와 [relative_rank_of_actual_upper_series](../Lean/SelmerRank/HigherSeriesRelative.lean#L35)를 거쳐 [relativeRank_of_shells_series](../Lean/SelmerRank/HigherSeriesRank.lean#L170), [relativeRank_series](../Lean/SelmerRank/HigherSeriesRank.lean#L29), [from_cells](../Lean/SelmerRank/OneSidedRank.lean#L241)로 이어진다. |
| Sha finiteness 없는 rank bound, closed-point 경로 | [short_rank_from_closed_point](../Lean/SelmerRankManuscript/ShortFromVojta.lean#L29) | [absolute_of_closed_point](../Lean/SelmerRankManuscript/Atlas.lean#L443)와 [manuscript_vojta_of_absolute](../Lean/SelmerRank/AllSections.lean#L90)로 원고의 section inequality를 얻고 바로 위 정리에 적용한다. |

## 공통 정의와 경로별 차이

[Targets](../Lean/SelmerRank/Targets.lean#L60)의 `Family`는 Selmer 평균에서 `(actualConductorData (local_conductor_complete K)).family negative`로, 두 rank 정리에서 `rootFamily R`로 구체화된다. 표본은 $N(E)<X$인 isomorphism class의 집합이다. 각 class의 weight는 1이다. 각 orbit의 $2\min(n_+,n_-)$를 더해 전체 표본 크기로 나누며 두 rank 정리는 [matchingLimit](../Lean/SelmerRank/Targets.lean#L183)과 [rankTarget_of_finite](../Lean/SelmerRank/Targets.lean#L228)에서 공통의 양의 극한 $B_K$를 얻는다.

Selmer 평균의 `negative`는 평균 계산에 쓰이지 않는다. Rank 정리에서는 실제 local root number의 bit로 `R`을 하나 정하고 같은 선택을 stability, Kramer–Tunnell 및 해당 parity 전제에 사용한다. [root_sign_product](../Lean/SelmerRank/RootSignProduct.lean#L76)가 matching에 쓰는 부호와 local sign의 곱을 연결한다. Sha finiteness를 쓰는 rank bound의 `hpar`는 기저 $K$ 위의 algebraic rank에 적용된다. Sha finiteness 없는 두 경로는 quadratic extension 위의 2-primary Selmer corank parity와 totally real field에서의 5-primary corank parity를 쓴다. 두 경로 모두 Sha finiteness를 가정하지 않는다.

Selmer 평균과 absolute rank의 증명은 $n-2$를 쓰는 spacing과 fixed extension의 추정을 이용한다. Vojta inequality에서는 하나의 $v_0$를 고정하고 각 $n\ge 3$과 rational $\tau>0$에 대해 모든 section에 공통인 $Z,C$를 먼저 고른다. Closed-point 경로에서는 [section_count_bound](../Lean/SelmerRank/AllSections.lean#L49)로 제외한 prime의 기여 $\log N v_0$를 상수에 흡수한다. 두 경로의 $n-1$ spacing은 [full_spacing](../Lean/SelmerRank/HigherVKSpacing.lean#L81)과 [chart_diagonal_of_VK](../Lean/SelmerRank/HigherVKSpacing.lean#L124)의 `ChartDiagonalInput K 1`에서 얻는다. Relative parity에 필요한 marked series의 상계와 Selmer 평균에 쓰는 고정 extension의 결과는 [markedSeriesConvergence_of_fixedExtension](../Lean/SelmerRank/FixedFieldVojta.lean#L109)에서 연결된다. 두 버전의 cylinder limit은 [FixedCylinderLimit](../Lean/SelmerRank/FixedCylinderLimit.lean#L14)과 [HigherSeriesCells](../Lean/SelmerRank/HigherSeriesCells.lean#L65)에서 함께 볼 수 있다.

[보조 결과의 타입과 공리](../Data/Verification/Final-Corollaries.log)에는 `equationClassEquiv`, `average_lt_one`, `average_lt_baseline`이 있다. 이 셋은 네 정리의 의존성 집계와 별도로 검사했다. Sha finiteness를 쓰는 rank bound에서 평균 rank가 1보다 작다는 결론에는 $B_K>1/6$이 필요하다. Sha finiteness 없는 rank bound에서는 $B_K>0$으로 $21/20$보다 작은 상계를 얻는다.

## 중간 모듈의 전제가 충족되는 위치

| 중간 정의 또는 조건 | 실제 산술 데이터와 연결하는 선언 |
|---|---|
| [LocalOrders](../Lean/SelmerRank/LocalOrders.lean)와 [ConductorProduct](../Lean/SelmerRank/ConductorProduct.lean)의 local exponent | [local_conductor_complete](../Lean/SelmerRank/HigherSwanDyadicBound.lean#L80)와 [actualConductor_exponent_eq](../Lean/SelmerRank/ActualConductor.lean#L59)를 거쳐 실제 conductor norm을 쓴다. |
| [MomentKey](../Lean/SelmerRank/MomentKey.lean#L113)의 `correctedHeight` | [correctedHeight_eq_orders](../Lean/SelmerRank/HeightComparison.lean#L98)와 [correctedHeight_eq_contentIdeal](../Lean/SelmerRank/HeightComparison.lean#L136)이 finite-prime orders와 content ideal을 연결한다. |
| [LocalInertia](../Lean/SelmerRank/LocalInertia.lean)의 division fiber와 restriction | [reduction_law_direct](../Lean/SelmerRank/HigherReductionIntegral.lean#L115)와 [inertia_restriction_direct](../Lean/SelmerRank/HigherInertiaDirect.lean#L14)를 [actualDivisionFiberCondition](../Lean/SelmerRank/GoodDivisionFibers.lean#L80) 및 [localInertiaCriterion_of_restriction](../Lean/SelmerRank/InertiaComparison.lean#L28)에 적용한다. |
| [ClosedVojtaTransfer](../Lean/SelmerRank/ClosedVojtaTransfer.lean)의 presentation과 contact | [support_bound_of_absolute](../Lean/SelmerRank/HigherAbsoluteHeight.lean#L65)에서 얻은 bound를 [fixedExtension_of_supportBound](../Lean/SelmerRank/ClosedPointSupportBound.lean#L41)에 넘긴다. 이 정리에서 degree와 contact 비교를 함께 적용한다. |
| [AbsoluteRankParity](../Lean/SelmerRank/AbsoluteRankParity.lean#L14)의 `PointShaFinitenessInput` | Sha finiteness를 쓰는 rank bound가 [point_sha_finiteness_of_sav](../Lean/SelmerRankManuscript/SAVFiniteness.lean#L45)를 통해 실제 localization kernel의 finiteness를 사용한다. SAV와의 대응에 비교식을 기록했다. |
| [PfaffianLocalSeries](../Lean/SelmerRank/PfaffianLocalSeries.lean#L11)와 [PfaffianPairNormalization](../Lean/SelmerRank/PfaffianPairNormalization.lean#L37)의 invariant 조건 | [pfaffian_relative](../Lean/SelmerRank/HigherPfaffianRelative.lean#L39), [pfaffian_irreducible](../Lean/SelmerRank/HigherPfaffianIrreducibility.lean#L33)와 [pfaffian_integral_invariants_direct](../Lean/SelmerRank/HigherPfaffianSliceTransfer.lean#L257)가 relative invariant, irreducibility와 integral invariant를 공급한다. |

## 대표 선택과 공통 계산

Level 4와 5의 각 retained class에 대해 Selmer 평균과 absolute rank의 증명은 선택한 대표와 원래 cocycle 사이의 transporter를 사용한다. [retained_models_ht_four](../Lean/SelmerRank/HigherQuadricArrival.lean#L54)와 [retained_models_ht_five](../Lean/SelmerRank/HigherPfaffianArrival.lean#L43)는 실제 모델, local integral translate, archimedean 대표 및 transporter를 함께 만든다. Relative parity를 쓰는 상계에 필요한 [retained_models_four](../Lean/SelmerRank/HigherQuadricArrival.lean#L76)와 [retained_models_five](../Lean/SelmerRank/HigherPfaffianArrival.lean#L67)는 같은 대표에서 transporter만 제외한 결론을 얻는다. Signed count의 [level 5 signed count](../Lean/SelmerRank/HigherSignedActualFive.lean#L34)와 Relative parity의 [level 5 upper estimate](../Lean/SelmerRank/HigherSeriesFive.lean#L409)가 이 차이를 보여 준다.

[omitted_index_of_count](../Lean/SelmerRank/HigherRecordPairTail.lean#L38)는 omitted class의 count에서 weighted error를 얻는다. Selmer 평균과 absolute rank의 증명은 [omitted_index](../Lean/SelmerRank/HigherRecordPairTail.lean#L79)에 fixed extension 추정을, Relative parity를 쓰는 증명은 [omitted_index_series](../Lean/SelmerRank/HigherSeriesTail.lean#L70)에 marked series 추정을 넣는다. [shell_integral_real](../Lean/SelmerRank/HigherShellHaar.lean#L60)의 실수 등식을 먼저 구하고 유한성을 사용해 [shell_integral](../Lean/SelmerRank/HigherShellHaar.lean#L81)의 `ENNReal` 등식을 얻는다.

[quadratic_norm_local](../Lean/SelmerRank/HigherHilbertExtension.lean#L113)은 characteristic zero field에서 quadratic norm의 좌표식과 norm map의 range를 연결한다. [prime_part_split_norm](../Lean/SelmerRank/HigherHilbertRaySplit.lean#L36)은 split prime의 unsigned witness를 주고 signed norm 판정이 이를 사용한다. [unitPower_noSquare](../Lean/SelmerRank/HigherQuadraticGlobalUnits.lean#L33)는 square map의 kernel에 관한 명제다. 같은 namespace에서 기존 이름 `unitPower_noCube`도 사용할 수 있다. [CubicNormIndex의 동명 정리](../Lean/SelmerRank/CubicUnitRatio.lean#L260)는 세제곱 map에 적용된다.

[재현 절차](../README.md#build-and-verify)
