import SelmerRank.QuarticUniformArch
import SelmerRank.ArchSignLaw

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open WeierstrassCurve NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField

namespace SelmerRank.QuarticPoint
variable {K : Type} [Field K] [NumberField K]

local instance archPairCurveCharZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

def archMixedLinear (v : InfinitePlace K) : mixedSpace K →ₗ[ℝ] ℂ :=
  if hv : v.IsReal then Complex.ofRealCLM.toLinearMap.comp (realPlaceLinear ⟨v,hv⟩)
  else complexPlaceLinear ⟨v,not_isReal_iff_isComplex.mp hv⟩

def archMixedCoordinates (x : mixedSpace K) : ArchSectionCoordinates K :=
  fun v => archMixedLinear v x

def archCompletionOfMixed (v : InfinitePlace K) (x : mixedSpace K) : v.Completion :=
  if hv : v.IsReal then (Completion.ringEquivRealOfIsReal hv).symm (x.1 ⟨v,hv⟩)
  else (Completion.ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hv)).symm
    (x.2 ⟨v,not_isReal_iff_isComplex.mp hv⟩)

omit [NumberField K] in
theorem archCompletionOfMixed_apply (v : InfinitePlace K) (x : mixedSpace K) :
    Completion.extensionEmbedding v (archCompletionOfMixed v x) = archMixedLinear v x := by
  unfold archCompletionOfMixed archMixedLinear
  split
  · rename_i hv
    rw [←Completion.extensionEmbeddingOfIsReal_apply hv]
    exact congrArg Complex.ofReal ((Completion.ringEquivRealOfIsReal hv).apply_symm_apply _)
  · rename_i hv
    exact (Completion.ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hv)).apply_symm_apply _

omit [NumberField K] in
theorem archMixedLinear_norm (v : InfinitePlace K) (x : mixedSpace K) :
    ‖archMixedLinear v x‖ = normAtPlace v x := by
  unfold archMixedLinear
  split
  · rename_i hv
    rw [normAtPlace_apply_of_isReal hv]
    exact Complex.norm_real _
  · rename_i hv
    rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp hv)]
    rfl

omit [NumberField K] in
theorem archCompletionOfMixed_norm (v : InfinitePlace K) (x : mixedSpace K) :
    ‖archCompletionOfMixed v x‖ = normAtPlace v x := by
  rw [←(Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _,
    archCompletionOfMixed_apply,archMixedLinear_norm]

omit [NumberField K] in
theorem archCompletionOfMixed_rational (v : InfinitePlace K) (x : K) :
    archCompletionOfMixed v (mixedEmbedding K x) = algebraMap K v.Completion x := by
  apply (Completion.extensionEmbedding v).injective
  rw [archCompletionOfMixed_apply]
  change archMixedLinear v (mixedEmbedding K x) =
    Completion.extensionEmbedding v (((WithAbs.equiv v.1).symm x : WithAbs v.1) : v.Completion)
  unfold archMixedLinear
  split
  · rename_i hv
    rw [←Completion.extensionEmbeddingOfIsReal_apply hv,Completion.extensionEmbeddingOfIsReal_coe]
    rfl
  · rw [Completion.extensionEmbedding_coe]
    rfl

theorem archMixedLinear_disc (v : InfinitePlace K) (p : ArchPair K) :
    archMixedLinear v (archDiscriminant p) =
      -16*(4*(archMixedLinear v p.1)^3+27*(archMixedLinear v p.2)^2) := by
  unfold archMixedLinear
  split
  · rename_i hv
    change ((-16*(4*(p.1.1 ⟨v,hv⟩)^3+27*(p.2.1 ⟨v,hv⟩)^2) : ℝ) : ℂ) = _
    push_cast
    rfl
  · rfl

def archPairCurve (p : ArchPair K) (v : InfinitePlace K) : WeierstrassCurve v.Completion :=
  ⟨0,0,0,archCompletionOfMixed v p.1,archCompletionOfMixed v p.2⟩

instance (p : ArchPair K) (v : InfinitePlace K) : (archPairCurve p v).IsShortNF := ⟨rfl,rfl,rfl⟩

theorem archPairCurve_discriminant (p : ArchPair K) (v : InfinitePlace K) :
    Completion.extensionEmbedding v (archPairCurve p v).Δ = archMixedLinear v (archDiscriminant p) := by
  rw [Δ_of_isShortNF,archMixedLinear_disc]
  simp only [archPairCurve,map_mul,map_neg,map_ofNat,map_add,map_pow,archCompletionOfMixed_apply]

theorem archPairCurve_elliptic (p : ArchPair K)
    (hd : ∀ v, 0 < normAtPlace v (archDiscriminant p)) (v : InfinitePlace K) :
    (archPairCurve p v).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]
  intro h
  have he := hd v
  rw [←archMixedLinear_norm,←archPairCurve_discriminant,h,map_zero,norm_zero] at he
  exact lt_irrefl _ he

theorem archPairCurve_rational (p : Pair K) (v : InfinitePlace K) :
    archPairCurve (archPairOf p) v = (shortCurve p)⁄v.Completion := by
  simp only [archPairCurve,archPairOf,archCompletionOfMixed_rational,shortCurve,baseChange,WeierstrassCurve.map,map_zero]

theorem archCoordinatesA_pair (p : ArchPair K) :
    archCoordinatesA (archPairCurve p) = archMixedCoordinates p.1 :=
  funext fun v => archCompletionOfMixed_apply v _

theorem archCoordinatesB_pair (p : ArchPair K) :
    archCoordinatesB (archPairCurve p) = archMixedCoordinates p.2 :=
  funext fun v => archCompletionOfMixed_apply v _

/-- The existing archSigns convention records negative discriminant.
The section label records stabilizer size four, hence positive discriminant at real places. -/
def archSectionSigns (a : RealPlaces K → Bool) : ArchSectionLabels K :=
  fun v => if hv : v.IsReal then !(a ⟨v,hv⟩) else true

theorem archSignVector_pair (p : ArchPair K) (hd : ∀ v, 0 < normAtPlace v (archDiscriminant p)) :
    archSignVector (archPairCurve p) = archSectionSigns (archSigns p) := by
  funext v
  change archSignLabel v (archCoordinatesA (archPairCurve p) v) (archCoordinatesB (archPairCurve p) v) = _
  rw [archCoordinatesA_pair,archCoordinatesB_pair]
  unfold archSectionSigns archSignLabel
  by_cases hv : v.IsReal
  · rw [ite_eq_left hv,dite_eq_left hv]
    let w : RealPlaces K := ⟨v,hv⟩
    have hn := hd v
    rw [normAtPlace_apply_of_isReal hv,norm_pos_iff] at hn
    have hne : (-16*(4*(p.1.1 w)^3+27*(p.2.1 w)^2) : ℝ) ≠ 0 := hn
    simp only [archMixedCoordinates,archMixedLinear,dite_eq_left hv,archSigns]
    change decide (threeReal (p.1.1 w) (p.2.1 w)) =
      !(decide ((-16*(4*(p.1.1 w)^3+27*(p.2.1 w)^2) : ℝ) < 0))
    unfold threeReal
    rcases lt_or_gt_of_ne hne with h|h
    · simp [show ¬(4*(p.1.1 w)^3+27*(p.2.1 w)^2 < 0) by linarith]
      linarith
    · simp [show 4*(p.1.1 w)^3+27*(p.2.1 w)^2 < 0 by linarith]
      linarith
  · rw [ite_eq_right hv,dite_eq_right hv]

end SelmerRank.QuarticPoint
