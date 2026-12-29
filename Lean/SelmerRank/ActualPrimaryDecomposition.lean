import SelmerRank.ActualMordellWeilMultiplication
import SelmerRank.InfiniteSelmerDecomposition

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem actualPrimarySha_finite_layer (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (E : IsoClass K) (p : ℕ) [Fact p.Prime] (hp : p≤5) (a : ℕ) :
    Finite (killedSubgroup (primarySubgroup (PointSha (shortCurve E.out)) p) (p^a)) := by
  let W := shortCurve E.out
  have hpos := (Fact.out : p.Prime).pos
  let : Finite (SelmerClasses W p) :=
    (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) (fun _=>false) C hf
      (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1 p hpos hp E
  let : Finite (killedSubgroup (PointSha W) p) := Finite.of_surjective _
    (selmerToShaTorsion_surjective W p (actualGeometricMultiplication_small E p hpos hp).1)
  let : Finite (killedSubgroup (PointSha W) (p^a)) := killed_primePower_finite p a
  exact Finite.of_equiv _ (primaryTorsionEquiv (PointSha W) p a)

theorem actualPrimarySha_decomposition (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (E : IsoClass K) (p : ℕ) [Fact p.Prime] (hp : p≤5) :
    ∃ (d : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Finite A),
      Nonempty (primarySubgroup (PointSha (shortCurve E.out)) p ≃+ ((Fin d→PadicDivisible p)×A)) := by
  let G := primarySubgroup (PointSha (shortCurve E.out)) p
  let : Finite (killedSubgroup G p) := by
    simpa only [pow_one] using actualPrimarySha_finite_layer hC hred hI C hf E p hp 1
  exact primary_group_decomposition p (Nat.card (killedSubgroup G p)) G rfl
    (fun x => ⟨x.property.choose,Subtype.ext x.property.choose_spec⟩)

theorem actualInfiniteSelmer_decomposition (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (E : IsoClass K) (p : ℕ) [Fact p.Prime] (hp : p≤5) :
    ∃ (d : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Finite A),
      Nonempty (primarySubgroup (PointSha (shortCurve E.out)) p ≃+ ((Fin d→PadicDivisible p)×A)) ∧
      Nonempty (InfiniteSelmer (shortCurve E.out) p ≃+ ((Fin (classRank K E+d)→PadicDivisible p)×A)) := by
  let W := shortCurve E.out
  let : AddGroup.FG W.toAffine.Point := classPoints_fg K (actualMordellWeil_withoutGeometricInput hC hred hI C hf) E
  have hdiv : ∀ i : ℕ, ∀ Q : GeometricPoints W, ∃ P, p^i•P=Q :=
    fun i => (actualGeometricMultiplication_primePower E p hp i).1
  obtain ⟨e⟩ := infiniteSelmer_split_Kummer W p hdiv
  obtain ⟨d,A,hA,hfin,⟨e'⟩⟩ := actualPrimarySha_decomposition hC hred hI C hf E p hp
  refine ⟨d,A,hA,hfin,⟨e'⟩,?_⟩
  let r := classRank K E
  let D := Fin r→PadicDivisible p
  change Nonempty (InfiniteSelmer W p ≃+ ((Fin (r+d)→PadicDivisible p)×A))
  change InfiniteSelmer W p ≃+ D×primarySubgroup (PointSha W) p at e
  exact ⟨e.trans (((AddEquiv.refl D).prodCongr e').trans ((AddEquiv.prodAssoc : (D × (Fin d→PadicDivisible p)) × A ≃+ D × ((Fin d→PadicDivisible p)×A)).symm.trans
    ((padicProductAppend p r d).prodCongr (AddEquiv.refl A))))⟩

end SelmerRank
