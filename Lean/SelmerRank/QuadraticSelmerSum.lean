import SelmerRank.QuadraticNegativeLocal
import SelmerRank.QuadraticSelmerTrace
import SelmerRank.FieldRestrictionSelmer

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical NumberField.LiesOver

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
    (p : Pair K) (m : ℕ)

local notation "LQ" => QuadraticField d h
local notation "W" => shortCurve p
local notation "V" => shortCurve (twistPair d p)
local notation "a" => quadraticClosureEquiv d h
local notation "χ" => quadraticGaloisCharacter d

theorem quadraticNegativeRestriction_mem_selmer [NumberField LQ] (c : TorsionCocycle V m)
    (hc : cocycleClass c ∈ selmerSubgroup V m) :
    cocycleClass (quadraticNegativeRestrictionCocycle d h p m c) ∈ selmerSubgroup (W⁄LQ) m := by
  constructor
  · intro w
    let : CharZero (w.adicCompletion LQ) :=
      charZero_of_injective_algebraMap (algebraMap LQ _).injective
    exact quadraticNegativeRestriction_localGood d h p m (finitePlaceEmbedding w) c
      ((fieldRestrictCocycle_localKummer_iff V (a).toAlgHom (finitePlaceEmbedding w) c).mp
        (fieldRestrictCocycle_finiteLocal V (a).toAlgHom c hc.1 w))
  · intro w
    let : IsScalarTower K LQ w.Completion := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let : CharZero w.Completion := charZero_of_injective_algebraMap (algebraMap LQ _).injective
    exact quadraticNegativeRestriction_localGood d h p m (infinitePlaceEmbedding w) c
      ((fieldRestrictCocycle_localKummer_iff V (a).toAlgHom (infinitePlaceEmbedding w) c).mp
        (fieldRestrictCocycle_infiniteLocal V (a).toAlgHom c hc.2 w))

theorem actualQuadraticSum_selmerCondition [NumberField LQ]
    (x : SelmerClasses W m) (y : SelmerClasses V m) :
    actualQuadraticH1Sum d h p m (x.val,y.val) ∈ selmerSubgroup (W⁄LQ) m := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  induction x using Quotient.inductionOn with
  | _ c =>
    induction y using Quotient.inductionOn with
    | _ u =>
      change actualQuadraticH1Sum d h p m (cocycleClass c,cocycleClass u) ∈ _
      rw [actualQuadraticH1Sum_class,cocycleClass_add]
      apply (selmerSubgroup (W⁄LQ) m).add_mem
      · exact (fieldRestrictSelmer W (a).toAlgHom m ⟨cocycleClass c,hx⟩).property
      · exact quadraticNegativeRestriction_mem_selmer d h p m u hy

/-- The sum of the two actual restriction maps, including the twist
isomorphism over the quadratic field, on finite-level Selmer groups. -/
def actualQuadraticSelmerSum [NumberField LQ] :
    SelmerClasses W m × SelmerClasses V m →+ SelmerClasses (W⁄LQ) m where
  toFun x := ⟨actualQuadraticH1Sum d h p m (x.1.val,x.2.val),
    actualQuadraticSum_selmerCondition d h p m x.1 x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (actualQuadraticH1Sum d h p m) (x.1.val,x.2.val) (y.1.val,y.2.val))

theorem actualQuadraticH1Sum_raise (n : ℕ) (hmn : m ∣ n)
    (x : TorsionH1 W m) (y : TorsionH1 V m) :
    actualQuadraticH1Sum d h p n (levelRaise hmn x,levelRaise hmn y) =
      levelRaise hmn (actualQuadraticH1Sum d h p m (x,y)) := by
  induction x using Quotient.inductionOn with
  | _ c =>
    induction y using Quotient.inductionOn with
    | _ u =>
      change actualQuadraticH1Sum d h p n (cocycleClass (cocycleRaise hmn c),cocycleClass (cocycleRaise hmn u)) =
        levelRaise hmn (actualQuadraticH1Sum d h p m (cocycleClass c,cocycleClass u))
      rw [actualQuadraticH1Sum_class,actualQuadraticH1Sum_class]
      rfl

theorem actualQuadraticSelmerSum_raise [NumberField LQ] (n : ℕ) (hmn : m ∣ n)
    (x : SelmerClasses W m) (y : SelmerClasses V m) :
    actualQuadraticSelmerSum d h p n (selmerRaise hmn x,selmerRaise hmn y) =
      selmerRaise hmn (actualQuadraticSelmerSum d h p m (x,y)) :=
  Subtype.ext (actualQuadraticH1Sum_raise d h p m n hmn x.val y.val)

theorem actualQuadraticSelmerSum_trace [NumberField LQ]
    (τ : GaloisAut K) (hτ : QuadraticTransfer.bit χ τ=1) (x : SelmerClasses (W⁄LQ) m) :
    actualQuadraticSelmerSum d h p m (actualQuadraticSelmerTrace d h p m τ hτ x) = 2 • x :=
  Subtype.ext (actualQuadraticH1Sum_trace d h p m τ hτ x.val)

theorem actualQuadraticSelmerTrace_sum [NumberField LQ]
    (τ : GaloisAut K) (hτ : QuadraticTransfer.bit χ τ=1) (x : SelmerClasses W m × SelmerClasses V m) :
    actualQuadraticSelmerTrace d h p m τ hτ (actualQuadraticSelmerSum d h p m x) = 2 • x := by
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst (actualQuadraticH1Trace_sum d h p m τ hτ (x.1.val,x.2.val))
  · exact congrArg Prod.snd (actualQuadraticH1Trace_sum d h p m τ hτ (x.1.val,x.2.val))

end SelmerRank
