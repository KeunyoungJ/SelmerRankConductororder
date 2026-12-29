import SelmerRank.TwistFlagWeight
import SelmerRank.FiniteTwistCosts

set_option autoImplicit false
noncomputable section
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def squareClassRepresentative (d : SquareClasses K) : Kˣ :=
  (QuotientGroup.mk'_surjective (squares K) d).choose

omit [NumberField K] in
theorem squareClassRepresentative_spec (d : SquareClasses K) :
    squareClass (squareClassRepresentative d) = d :=
  (QuotientGroup.mk'_surjective (squares K) d).choose_spec

def classRootRatioBit {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (E : IsoClass K) (d : Kˣ) : ZMod 2 :=
  (∑ w : NumberField.InfinitePlace K, archHilbertBit w d (shortCurve E.out).Δ') +
    (∑ v ∈ ramifiedPlaces H d, ramifiedRatioBit R E d v) +
    ∑ᶠ v, quotientCharacterBit (hC := hC) H E d v

def classTwistTest {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (X : ℝ) (E : IsoClass K) :
    Γ.val → Bool × Bool :=
  fun d =>
    let u := squareClassRepresentative d.val
    (decide (((actualConductorData hC).candidateNorm E : ℝ)/X * actualTwistCost (hC := hC) H E u < 1),
      decide (classRootRatioBit R H E u = 1))

theorem classTwistTest_eq_flags {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (h : FiniteCutoffs ((actualConductorData hC).family (rootNegative R)))
    (X : ℝ) (hX : 0 < X) (E : IsoClass K) :
    classTwistTest R H Γ X E =
      twistFlags ((actualConductorData hC).family (rootNegative R)) h Γ X E := by
  funext d
  let u := squareClassRepresentative d.val
  have hu := squareClassRepresentative_spec d.val
  have hN := twist_bound_iff R H E u hX
  rw [hu] at hN
  have hr := globalRootRatio R H E u
  rw [hu] at hr
  change globalRootBit R (twist d.val E)+globalRootBit R E = classRootRatioBit R H E u at hr
  have hs := rootNegative_ne_iff R E (twist d.val E)
  rw [add_comm,hr] at hs
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [classTwistTest,twistFlags,decide_eq_true_eq,sample,Set.Finite.mem_toFinset]
    exact hN.symm
  · apply Bool.eq_iff_iff.mpr
    simp only [classTwistTest,twistFlags,decide_eq_true_eq]
    exact hs.symm.trans ne_comm

theorem classSubgroupWeight_test {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (h : FiniteCutoffs ((actualConductorData hC).family (rootNegative R)))
    (X : ℝ) (hX : 0 < X) (E : IsoClass K) :
    subgroupWeight ((actualConductorData hC).family (rootNegative R)) h Γ X E =
      if regularClass E then flagWeight Γ (classTwistTest R H Γ X E) else 0 := by
  rw [subgroupWeight_eq_flags,classTwistTest_eq_flags R H Γ h X hX]

theorem classTwistThresholds_finite (hC : LocalConductorInput K) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) :
    {t : ℝ | ∃ (d : Γ.val) (E : IsoClass K),
      t = (actualTwistCost (hC := hC) H E (squareClassRepresentative d.val))⁻¹}.Finite := by
  let := Γ.property
  let f := fun d : Γ.val => Set.range (fun E => (actualTwistCost (hC := hC) H E (squareClassRepresentative d.val))⁻¹)
  have hf (d : Γ.val) : (f d).Finite := by
    have h := (actualTwistCost_finite hC H (squareClassRepresentative d.val)).image (fun x : ℝ => x⁻¹)
    apply h.subset
    rintro x ⟨E,rfl⟩
    exact ⟨_,⟨E,rfl⟩,rfl⟩
  apply (Set.finite_iUnion hf).subset
  intro t ht
  obtain ⟨d,E,rfl⟩ := ht
  exact Set.mem_iUnion.mpr ⟨d,⟨E,rfl⟩⟩

end SelmerRank
