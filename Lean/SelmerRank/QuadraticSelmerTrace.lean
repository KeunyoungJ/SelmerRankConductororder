import SelmerRank.QuadraticTraceAllPlaces

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
open QuadraticTransfer
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
    (p : Pair K) (m : ℕ)

local notation "LQ" => QuadraticField d h
local notation "W" => shortCurve p
local notation "V" => shortCurve (twistPair d p)
local notation "χ" => quadraticGaloisCharacter d

theorem actualQuadraticTrace_selmerCondition [NumberField LQ]
    (τ : GaloisAut K) (hτ : bit χ τ=1) (x : SelmerClasses (W⁄LQ) m) :
    (actualQuadraticH1Trace d h p m τ hτ x.val).1 ∈ selmerSubgroup W m ∧
      (actualQuadraticH1Trace d h p m τ hτ x.val).2 ∈ selmerSubgroup V m := by
  obtain ⟨a,ha⟩ := x
  induction a using Quotient.inductionOn with
  | _ c =>
    change (actualQuadraticH1Trace d h p m τ hτ (cocycleClass c)).1 ∈ selmerSubgroup W m ∧
      (actualQuadraticH1Trace d h p m τ hτ (cocycleClass c)).2 ∈ selmerSubgroup V m
    rw [actualQuadraticH1Trace_class]
    exact ⟨⟨fun v => (quadraticTrace_finiteLocal d h p m τ hτ c ha.1 v).1,
      fun v => (quadraticTrace_infiniteLocal d h p m τ hτ c ha.2 v).1⟩,
      ⟨fun v => (quadraticTrace_finiteLocal d h p m τ hτ c ha.1 v).2,
      fun v => (quadraticTrace_infiniteLocal d h p m τ hτ c ha.2 v).2⟩⟩

/-- The actual two cohomological trace maps restrict to the actual
finite-level Selmer groups, at every place. -/
def actualQuadraticSelmerTrace [NumberField LQ]
    (τ : GaloisAut K) (hτ : bit χ τ=1) :
    SelmerClasses (W⁄LQ) m →+ SelmerClasses W m × SelmerClasses V m where
  toFun x := (⟨(actualQuadraticH1Trace d h p m τ hτ x.val).1,
      (actualQuadraticTrace_selmerCondition d h p m τ hτ x).1⟩,
    ⟨(actualQuadraticH1Trace d h p m τ hτ x.val).2,
      (actualQuadraticTrace_selmerCondition d h p m τ hτ x).2⟩)
  map_zero' := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (map_zero (actualQuadraticH1Trace d h p m τ hτ))
    · exact congrArg Prod.snd (map_zero (actualQuadraticH1Trace d h p m τ hτ))
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (map_add (actualQuadraticH1Trace d h p m τ hτ) x.val y.val)
    · exact congrArg Prod.snd (map_add (actualQuadraticH1Trace d h p m τ hτ) x.val y.val)

theorem actualQuadraticH1Trace_raise (τ : GaloisAut K) (hτ : bit χ τ=1)
    (n : ℕ) (hmn : m ∣ n) (x : TorsionH1 (W⁄LQ) m) :
    actualQuadraticH1Trace d h p n τ hτ (levelRaise hmn x) =
      (levelRaise hmn (actualQuadraticH1Trace d h p m τ hτ x).1,
        levelRaise hmn (actualQuadraticH1Trace d h p m τ hτ x).2) := by
  induction x using Quotient.inductionOn with
  | _ c =>
    change actualQuadraticH1Trace d h p n τ hτ (cocycleClass (cocycleRaise hmn c)) =
      (levelRaise hmn (actualQuadraticH1Trace d h p m τ hτ (cocycleClass c)).1,
        levelRaise hmn (actualQuadraticH1Trace d h p m τ hτ (cocycleClass c)).2)
    rw [actualQuadraticH1Trace_class,actualQuadraticH1Trace_class]
    rfl

theorem actualQuadraticSelmerTrace_raise [NumberField LQ]
    (τ : GaloisAut K) (hτ : bit χ τ=1) (n : ℕ) (hmn : m ∣ n) (x : SelmerClasses (W⁄LQ) m) :
    actualQuadraticSelmerTrace d h p n τ hτ (selmerRaise hmn x) =
      (selmerRaise hmn (actualQuadraticSelmerTrace d h p m τ hτ x).1,
        selmerRaise hmn (actualQuadraticSelmerTrace d h p m τ hτ x).2) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst (actualQuadraticH1Trace_raise d h p m τ hτ n hmn x.val)
  · exact congrArg Prod.snd (actualQuadraticH1Trace_raise d h p m τ hτ n hmn x.val)

end SelmerRank
