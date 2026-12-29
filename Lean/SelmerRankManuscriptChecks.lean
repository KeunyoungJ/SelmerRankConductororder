import SelmerRankManuscript
import Lean

open Lean SelmerRank SelmerRank.HigherRecord

/-! Independently inspect the actual declaration types and their checked dependency
closures. Record type and proof dependencies separately, including generated declarations. -/

private partial def collect (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some m := env.getModuleIdxFor? n | return
  let moduleName := env.header.moduleNames[m]!
  unless (`SelmerRank).isPrefixOf moduleName || (`Conductor).isPrefixOf moduleName ||
      (`OAI).isPrefixOf moduleName || (`SelmerRankManuscript).isPrefixOf moduleName do
    return
  modify (·.insert n)
  let some ci := env.checked.get.find? n | return
  for d in ci.getUsedConstantsAsSet do collect env d

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 4096 in
run_cmd do
  let env ← getEnv
  for root in [``selmer_mean_by_conductor, ``rank_bounds_with_sha_finiteness, ``relative_rank_orbit_conductor,
      ``short_rank_from_closed_point] do
    let some ci := env.checked.get.find? root | throwError "missing {root}"
    let closure := ((collect env root).run {}).2
    let mut fromType : NameSet := {}
    for n in ci.type.getUsedConstantsAsSet do
      fromType := ((collect env n).run fromType).2
    logInfo m!"{root} | closure {closure.size} | type {fromType.size}"
    let required := if root == ``selmer_mean_by_conductor then
      [``mean_orbit_conductor, ``absolute_of_closed_point, ``closed_point_application,
        ``reduction_count, ``difference_line_big, ``canonical_atlas_data]
    else if root == ``rank_bounds_with_sha_finiteness then
      [``rank_orbit_conductor, ``absolute_of_closed_point, ``point_sha_finiteness_of_sav,
        ``sav_sha_injective, ``projective_add_equiv_from_coordinates,
        ``shaPrimaryOnTwoDivisionField_of_finiteness_actualMultiplication,
        ``kramer_of_sign_identity, ``root_sign_product]
    else [``ManuscriptVojta, ``graph_vojta_of_manuscript, ``section_count_graph,
      ``section_height_graph, ``kramer_of_sign_identity, ``root_sign_product,
      ``KramerExtensionCorankParityInput, ``actualFiveCorank]
    let extra := if root == ``short_rank_from_closed_point then
      [``relative_rank_orbit_conductor, ``absolute_of_closed_point, ``closed_point_application,
        ``manuscript_vojta_of_absolute, ``section_model_hit, ``section_count_bound,
        ``OAI.NumberTheory.Vojta.Geometry.ClosedPointTruncatedBound]
    else []
    let common := [``FieldCountInput, ``BrauerRestrictionInput, ``local_conductor_complete,
      ``WildPotentialInput, ``BarroeroWidmerProjectionInput]
    for n in required ++ extra ++ common do
      unless closure.contains n do throwError "{root} missing {n}"
    if root != ``relative_rank_orbit_conductor then
      unless fromType.contains ``OAI.NumberTheory.Vojta.Geometry.ClosedPointTruncatedBound do
        throwError "{root}: missing the closed-point statement in the type"
    if root == ``rank_bounds_with_sha_finiteness then
      unless fromType.contains ``SAV.Theorem1_2 do
        throwError "Rank bound with Sha finiteness: missing SAV.Theorem1_2 in the type"
    for n in closure do
      let some m := env.getModuleIdxFor? n | throwError "unresolved {n}"
      let moduleName := env.header.moduleNames[m]!
      let some d := env.checked.get.find? n | throwError "unchecked {n}"
      let path := if fromType.contains n then "type" else "proof"
      logInfo m!"{root} | {path} | {moduleName} | {n}"
      if root != ``rank_bounds_with_sha_finiteness && (n == ``PointShaFinitenessInput ||
          n == ``DokchitserAbsoluteParityInput || n == ``ShaPrimaryOnTwoDivisionField ||
          n == ``DokchitserAbsoluteParityInput_actualMultiplication) then
        throwError "{root}: absolute rank parity or Sha finiteness in dependency closure"
      if root != ``rank_bounds_with_sha_finiteness && ((`SAV).isPrefixOf n ||
          (`OAI.NumberTheory.ShaAV).isPrefixOf moduleName ||
          n == ``ShaPrimaryOnTwoDivisionField_actualMultiplication ||
          n == ``point_sha_finiteness_of_sav || n == ``SilvermanWeierstrassModel) then
        throwError "unexpected Sha finiteness path: {n}"
      if root == ``short_rank_from_closed_point && fromType.contains ``ManuscriptVojta then
        throwError "The closed-point rank theorem still assumes ManuscriptVojta"
      if root == ``relative_rank_orbit_conductor && (n == ``AbsolutePointHeightBound ||
          n == ``OAI.NumberTheory.Vojta.Geometry.ClosedPointTruncatedBound) then
        throwError "unexpected absolute input: {n}"
      if d.type.hasSorry || (d.value? true).any Expr.hasSorry then
        throwError "{root}: sorry in {n}"

#check selmer_mean_by_conductor
#check rank_bounds_with_sha_finiteness
#check relative_rank_orbit_conductor
#check short_rank_from_closed_point
#print axioms SelmerRank.HigherRecord.selmer_mean_by_conductor
#print axioms SelmerRank.HigherRecord.rank_bounds_with_sha_finiteness
#print axioms SelmerRank.HigherRecord.relative_rank_orbit_conductor
#print axioms SelmerRank.HigherRecord.short_rank_from_closed_point
#print axioms SelmerRank.HigherRecord.manuscript_graph_boundary
