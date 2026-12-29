import SelmerRank.CompletionPrimitive

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField.LiesOver

namespace SelmerRank
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v]

@[instance_reducible] def infiniteCompletionNontrivialNorm : NontriviallyNormedField v.Completion :=
  NontriviallyNormedField.ofNormNeOne ⟨2,by
    let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
    norm_num,by
    have h := (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero _) (2:v.Completion)
    rw [map_ofNat,Complex.norm_ofNat] at h
    linarith⟩

/-- The primitive element also generates the actual extension at each
archimedean completion, including a split completion of degree one. -/
theorem infiniteCompletion_generated (r : L) (hr : Algebra.adjoin K ({r}:Set L) = ⊤) :
    Algebra.adjoin v.Completion ({algebraMap L w.Completion r}:Set w.Completion) = ⊤ := by
  let := infiniteCompletionNontrivialNorm v
  let : IsScalarTower K L w.Completion := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : IsIntegral K r := Algebra.IsIntegral.isIntegral _
  have hi : IsIntegral K (algebraMap L w.Completion r) :=
    hint.map (IsScalarTower.toAlgHom K L w.Completion)
  have hdense : DenseRange (algebraMap L w.Completion) :=
    (InfinitePlace.Completion.denseRange_coe w).comp
      (WithAbs.equiv w.1).symm.surjective.denseRange (InfinitePlace.Completion.continuous_coe w)
  exact dense_adjoin_eq_top (K:=K) (F:=v.Completion) (E:=w.Completion) r hr
    (hi.tower_top (A:=v.Completion)) hdense

end SelmerRank
