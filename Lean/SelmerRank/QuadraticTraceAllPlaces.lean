import SelmerRank.QuadraticTraceCompletion
import SelmerRank.CompletionPlaceExistence
import SelmerRank.CompletionTransport
import SelmerRank.InfiniteCompletionTransport

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical NumberField.LiesOver

namespace SelmerRank
open QuadraticTransfer

variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
    (p : Pair K) (m : ℕ)

local notation "LQ" => QuadraticField d h
local notation "W" => shortCurve p
local notation "V" => shortCurve (twistPair d p)
local notation "χ" => quadraticGaloisCharacter d

theorem quadraticTrace_finiteLocal [NumberField LQ]
    (τ : GaloisAut K) (hτ : bit χ τ=1)
    (c : TorsionCocycle (W⁄LQ) m)
    (hc : ∀ w : FinitePrime LQ, LocalKummerCondition (W⁄LQ) (finitePlaceEmbedding w) c)
    (v : FinitePrime K) :
    LocalKummerCondition W (finitePlaceEmbedding v) (quadraticTracePositiveCocycle d h p m τ hτ c) ∧
      LocalKummerCondition V (finitePlaceEmbedding v) (quadraticTraceNegativeCocycle d h p m τ hτ c) := by
  obtain ⟨w,hw⟩ := exists_finitePrime_above (L:=LQ) v
  let : w.asIdeal.LiesOver v.asIdeal := hw
  let σ := quadraticFieldAut d h τ
  let w' := transportedFinitePrime σ.toRingEquiv w
  let F := v.adicCompletion K
  let E := w.adicCompletion LQ
  let E' := w'.adicCompletion LQ
  let : Algebra F E := finiteCompletionAlgebra v w
  let : IsScalarTower K F E := finiteCompletionTower v w
  let : Module.Finite F E := finiteCompletionFinite v w
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap LQ E).injective
  let : CharZero E' := charZero_of_injective_algebraMap (algebraMap LQ E').injective
  let e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E :=
    (IsAlgClosure.equivOfAlgebraic F E _ _).symm
  let β : E' ≃+* E := finiteCompletionTransportEquiv σ.toRingEquiv w
  have hβ (x : LQ) : β (algebraMap LQ E' x) = algebraMap LQ E (σ x) :=
    finiteCompletionTransportEquiv_algebraMap σ.toRingEquiv w x
  let r := algebraMap LQ E (quadraticRoot d h)
  have hr : r^2 = algebraMap K E (d:K) := by
    dsimp [r]
    rw [← map_pow,quadraticRoot_sq,← IsScalarTower.algebraMap_apply]
  have hgen : Algebra.adjoin F ({r}:Set E) = ⊤ :=
    finiteCompletion_generated v w (quadraticRoot d h) (AdjoinRoot.adjoinRoot_eq_top (f:=quadraticPolynomial d))
  exact quadraticTrace_localGood_of_completions d h p m (F:=F) (E:=E) (E':=E') e
    (finitePlaceEmbedding w) τ hτ β hβ r hr hgen c (hc w)
    (fun j' => localKummerCondition_change_embedding (W⁄LQ) _ _ c (hc w')) (finitePlaceEmbedding v)

theorem quadraticTrace_infiniteLocal [NumberField LQ]
    (τ : GaloisAut K) (hτ : bit χ τ=1)
    (c : TorsionCocycle (W⁄LQ) m)
    (hc : ∀ w : InfinitePlace LQ, LocalKummerCondition (W⁄LQ) (infinitePlaceEmbedding w) c)
    (v : InfinitePlace K) :
    LocalKummerCondition W (infinitePlaceEmbedding v) (quadraticTracePositiveCocycle d h p m τ hτ c) ∧
      LocalKummerCondition V (infinitePlaceEmbedding v) (quadraticTraceNegativeCocycle d h p m τ hτ c) := by
  obtain ⟨w,hw⟩ := exists_infinitePlace_above (L:=LQ) v
  let : w.LiesOver v := hw
  let σ := quadraticFieldAut d h τ
  let w' := transportedInfinitePlace σ.toRingEquiv w
  let F := v.Completion
  let E := w.Completion
  let E' := w'.Completion
  let : IsScalarTower K LQ w.Completion := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower K LQ w'.Completion := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Module.Finite F E := infiniteCompletionFinite_of_primitive v w (quadraticRoot d h)
    (AdjoinRoot.adjoinRoot_eq_top (f:=quadraticPolynomial d))
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap LQ E).injective
  let : CharZero E' := charZero_of_injective_algebraMap (algebraMap LQ E').injective
  let e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E :=
    (IsAlgClosure.equivOfAlgebraic F E _ _).symm
  let β : E' ≃+* E := infiniteCompletionTransportEquiv σ.toRingEquiv w
  have hβ (x : LQ) : β (algebraMap LQ E' x) = algebraMap LQ E (σ x) :=
    infiniteCompletionTransportEquiv_algebraMap σ.toRingEquiv w x
  let r := algebraMap LQ E (quadraticRoot d h)
  have hr : r^2 = algebraMap K E (d:K) := by
    dsimp [r]
    rw [← map_pow,quadraticRoot_sq,← IsScalarTower.algebraMap_apply]
  have hgen : Algebra.adjoin F ({r}:Set E) = ⊤ :=
    infiniteCompletion_generated v w (quadraticRoot d h) (AdjoinRoot.adjoinRoot_eq_top (f:=quadraticPolynomial d))
  exact quadraticTrace_localGood_of_completions d h p m (F:=F) (E:=E) (E':=E') e
    (infinitePlaceEmbedding w) τ hτ β hβ r hr hgen c (hc w)
    (fun j' => localKummerCondition_change_embedding (W⁄LQ) _ _ c (hc w')) (infinitePlaceEmbedding v)

end SelmerRank
