import SelmerRank.FieldRestrictionKummer
import SelmerRank.CompletionExtensionMap

set_option autoImplicit false
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField NumberField.LiesOver

namespace SelmerRank

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (W : WeierstrassCurve K) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

theorem fieldRestrictCocycle_finiteLocal {m : ℕ} (c : TorsionCocycle W m)
    (h : ∀ v : FinitePrime K, LocalKummerCondition W (finitePlaceEmbedding v) c)
    (w : FinitePrime L) :
    LocalKummerCondition (W⁄L) (finitePlaceEmbedding w) (fieldRestrictCocycle W i m c) := by
  let v := underPrime K w
  let : Algebra (v.adicCompletion K) (w.adicCompletion L) := finiteCompletionAlgebra v w
  let : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) := finiteCompletionTower v w
  let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let : CharZero (w.adicCompletion L) := charZero_of_injective_algebraMap (algebraMap L _).injective
  let j : AlgebraicClosure (v.adicCompletion K) →ₐ[v.adicCompletion K] AlgebraicClosure (w.adicCompletion L) :=
    IsAlgClosed.lift
  have he := localKummerCondition_extend W (finitePlaceEmbedding v) j c (h v)
  apply (fieldRestrictCocycle_localKummer_iff W i (finitePlaceEmbedding w) c).mpr
  exact localKummerCondition_change_embedding W _ _ c he

theorem fieldRestrictCocycle_infiniteLocal {m : ℕ} (c : TorsionCocycle W m)
    (h : ∀ v : InfinitePlace K, LocalKummerCondition W (infinitePlaceEmbedding v) c)
    (w : InfinitePlace L) :
    LocalKummerCondition (W⁄L) (infinitePlaceEmbedding w) (fieldRestrictCocycle W i m c) := by
  let v := w.comap (algebraMap K L)
  let : w.LiesOver v := ⟨rfl⟩
  let : IsScalarTower K L w.Completion := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
  let : CharZero w.Completion := charZero_of_injective_algebraMap (algebraMap L _).injective
  let j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion := IsAlgClosed.lift
  have he := localKummerCondition_extend W (infinitePlaceEmbedding v) j c (h v)
  apply (fieldRestrictCocycle_localKummer_iff W i (infinitePlaceEmbedding w) c).mpr
  exact localKummerCondition_change_embedding W _ _ c he

/-- Actual Selmer classes are preserved by restriction to any extension
of number fields. -/
def fieldRestrictSelmer (m : ℕ) : SelmerClasses W m →+ SelmerClasses (W⁄L) m where
  toFun a := ⟨fieldRestrictH1 W i m a.val,by
    obtain ⟨a,h⟩ := a
    induction a using Quotient.inductionOn with
    | _ c =>
      exact ⟨fieldRestrictCocycle_finiteLocal W i c h.1,
        fieldRestrictCocycle_infiniteLocal W i c h.2⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

theorem fieldRestrictSelmer_raise (m n : ℕ) (h : m ∣ n) (a : SelmerClasses W m) :
    fieldRestrictSelmer W i n (selmerRaise h a) =
      selmerRaise h (fieldRestrictSelmer W i m a) :=
  Subtype.ext (fieldRestrictH1_raise W i m n h a.val)

end SelmerRank
